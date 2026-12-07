/**
 * Inductive type declarations. `declareInductive` checks a declaration (parameters, universe sizes,
 * positivity of recursive fields, whether a proposition may eliminate into Type) and registers the
 * type, its constructors and its recursor; `buildRecursor` constructs the recursor's type and one
 * reduction rule per constructor for a given motive universe.
 */
import { TypeCheckError } from "./kernel.js";
import type { Kernel, RecursorParts } from "./kernel.js";
import { print } from "./print.js";
import {
  abstract,
  app,
  assertUniverseLevel,
  constant,
  constants,
  equals,
  freeVars,
  freshName,
  fvar,
  instantiate,
  isClosed,
  sort,
  spine,
  toTerm,
} from "./term.js";
import type { Declaration, InductiveSpec, Local, Term } from "./types.js";

/** Everything the environment remembers about an accepted inductive type. */
export interface InductiveInfo {
  readonly name: string;
  readonly numParams: number;
  readonly numIndices: number;
  readonly level: number;
  readonly type: Term;
  readonly ctors: ReadonlyArray<{ readonly name: string; readonly type: Term }>;
  readonly largeElim: boolean;
  /** Recursor type and rules per motive universe, built on first use. */
  readonly recursors: Map<number, RecursorParts>;
}

/** A local that remembers the name its binder was written with, to give back when it is bound again. */
interface Bound extends Local {
  readonly hint: string;
}

const local = (entry: Local): Term => fvar(entry.name);

/** Binds each local in turn, innermost last, as `∀` or `fun`. Later local types may mention earlier locals. */
function close(kind: "pi" | "lam", locals: readonly Bound[], body: Term): Term {
  return locals.reduceRight<Term>(
    (acc, entry) => toTerm({ kind, name: entry.hint, type: entry.type, body: abstract(acc, entry.name) }),
    body,
  );
}

/** Hands out names that are distinct from `avoid` and from every name it has handed out before. */
function namer(avoid: Iterable<string> = []): (hint: string) => string {
  const taken = new Set<string>(avoid);
  return (hint) => {
    const name = freshName(hint, (candidate) => taken.has(candidate));
    taken.add(name);
    return name;
  };
}

/** Opens leading `∀` binders as written, without reducing. `count` limits how many; omit it to open all. */
function openPis(type: Term, fresh: (hint: string) => string, count?: number): { locals: Bound[]; body: Term } {
  const locals: Bound[] = [];
  let body = type;
  while (body.kind === "pi" && (count === undefined || locals.length < count)) {
    const entry = { name: fresh(body.name), hint: body.name, type: body.type };
    locals.push(entry);
    body = instantiate(body.body, local(entry));
  }
  return { locals, body };
}

/** Drops the `I.` prefix from a constructor name, for use as the binder name of its minor premise. */
function shortName(inductive: string, ctor: string): string {
  return ctor.startsWith(`${inductive}.`) ? ctor.slice(inductive.length + 1) : ctor;
}

function assertClosedCanonicalTerm(raw: Term, label: string): Term {
  const canon = toTerm(raw);
  if (!isClosed(canon)) {
    throw new TypeCheckError(`${label} contains a loose bound variable`);
  }
  const fvs = freeVars(canon);
  if (fvs.size > 0) {
    const first = fvs.values().next().value!;
    throw new TypeCheckError(`unknown free variable "${first}"`);
  }
  return canon;
}

/**
 * Validates an inductive declaration and registers the type, its constructors and its recursor
 * through `define`. Throws `TypeCheckError` on the first problem; the caller rolls back.
 *
 * Accepted: parameters, indices, and recursive fields of the form `∀ ys, I params indices`.
 * Not accepted: mutual or nested inductives, or recursive occurrences hidden behind a definition.
 */
export function declareInductive(spec: InductiveSpec, kernel: Kernel, define: (decl: Declaration) => void): InductiveInfo {
  if (!spec || typeof spec !== "object" || typeof spec.name !== "string" || spec.name.length === 0) {
    throw new TypeCheckError("inductive name must be a non-empty string");
  }
  const { name, numParams } = spec;
  const fail: (message: string) => never = (message) => {
    throw new TypeCheckError(`inductive ${name}: ${message}`);
  };
  if (!Array.isArray(spec.ctors)) fail("ctors must be an array");
  if (!Number.isSafeInteger(numParams) || numParams < 0) fail(`invalid parameter count ${numParams}`);

  const indType = assertClosedCanonicalTerm(spec.type, `inductive ${name}`);
  const canonCtors = spec.ctors.map((c) => {
    if (!c || typeof c !== "object" || typeof c.name !== "string" || c.name.length === 0) {
      fail("constructor name must be a non-empty string");
    }
    return Object.freeze({ name: c.name, type: assertClosedCanonicalTerm(c.type, `constructor ${c.name}`) });
  });

  const avoid = new Set<string>([name, ...canonCtors.map((c) => c.name)]);
  const fresh = namer(avoid);

  kernel.inferSort(indType);
  const { locals: params, body: afterParams } = openPis(indType, fresh, numParams);
  if (params.length < numParams) fail(`the type does not start with ${numParams} parameters`);
  const { locals: indices, body: universe } = openPis(afterParams, fresh);
  if (universe.kind !== "sort") return fail(`the type must end in a universe such as Prop or Type, not ${print(universe)}`);
  const level = universe.level;
  const numIndices = indices.length;
  const paramVars = params.map(local);

  define(
    Object.freeze({
      kind: "inductive",
      name,
      type: indType,
      numParams,
      numIndices,
      level,
      ctors: Object.freeze(canonCtors.map((c) => c.name)),
    }),
  );

  /** A recursive field must look like `∀ ys, I params indices`, with `I` nowhere else in it. */
  const checkPositive = (fieldType: Term, ctor: string): void => {
    let t = fieldType;
    while (t.kind === "pi") {
      if (constants(t.type).has(name)) {
        fail(`constructor ${ctor} has a non-positive occurrence of ${name}, to the left of an arrow in ${print(fieldType)}`);
      }
      t = t.body;
    }
    const [head, args] = spine(t);
    const wellFormed =
      head.kind === "const" &&
      head.name === name &&
      head.levels.length === 0 &&
      args.length === numParams + numIndices &&
      paramVars.every((param, i) => equals(args[i]!, param)) &&
      args.slice(numParams).every((arg) => !constants(arg).has(name));
    if (!wellFormed) {
      fail(`constructor ${ctor} uses ${name} in a field in an unsupported way: ${print(fieldType)}`);
    }
  };

  // Decides whether a proposition may be eliminated into Type: only when it carries no data.
  let largeElim = level > 0 || canonCtors.length <= 1;

  for (const ctor of canonCtors) {
    kernel.inferSort(ctor.type);
    let t = ctor.type;
    for (const [i, param] of params.entries()) {
      if (t.kind !== "pi" || !kernel.isDefEq(t.type, param.type, params.slice(0, i))) {
        return fail(`constructor ${ctor.name} must take the same ${numParams} parameters as ${name}, in the same order`);
      }
      t = instantiate(t.body, local(param));
    }

    const ctx: Local[] = [...params];
    const fields: Array<{ entry: Local; isProof: boolean }> = [];
    while (t.kind === "pi") {
      const entry = { name: fresh(t.name), type: t.type };
      const fieldLevel = kernel.inferSort(entry.type, ctx);
      if (level > 0 && fieldLevel > level) {
        fail(`constructor ${ctor.name} has a field of type ${print(entry.type)} in Sort ${fieldLevel}, too large for Sort ${level}`);
      }
      if (constants(entry.type).has(name)) checkPositive(entry.type, ctor.name);
      fields.push({ entry, isProof: fieldLevel === 0 });
      ctx.push(entry);
      t = instantiate(t.body, local(entry));
    }

    const [head, args] = spine(t);
    const returnsSelf =
      head.kind === "const" &&
      head.name === name &&
      head.levels.length === 0 &&
      args.length === numParams + numIndices &&
      paramVars.every((param, i) => equals(args[i]!, param));
    if (!returnsSelf) {
      fail(`constructor ${ctor.name} must return ${print(app(constant(name), ...paramVars))} applied to ${numIndices} indices, not ${print(t)}`);
    }
    const resultIndices = args.slice(numParams);
    if (resultIndices.some((arg) => constants(arg).has(name))) {
      fail(`constructor ${ctor.name} mentions ${name} inside an index`);
    }
    if (level === 0 && !fields.every((f) => f.isProof || resultIndices.some((arg) => equals(arg, local(f.entry))))) {
      largeElim = false;
    }
  }

  for (const [index, ctor] of canonCtors.entries()) {
    const { locals: all } = openPis(ctor.type, namer(avoid));
    define(
      Object.freeze({
        kind: "ctor",
        name: ctor.name,
        type: ctor.type,
        inductive: name,
        index,
        numParams,
        numFields: all.length - numParams,
      }),
    );
  }
  define(
    Object.freeze({
      kind: "rec",
      name: `${name}.rec`,
      inductive: name,
      largeElim,
      numParams,
      numIndices,
      numMinors: canonCtors.length,
    }),
  );

  return Object.freeze({
    name,
    numParams,
    numIndices,
    level,
    type: indType,
    ctors: Object.freeze(canonCtors),
    largeElim,
    recursors: new Map(),
  });
}

/**
 * Builds `I.rec` for one universe level of the motive:
 *
 *   I.rec : ∀ params (motive : ∀ indices, I params indices → Sort level) minors indices (t : I params indices),
 *             motive indices t
 *
 * with one minor premise per constructor, taking its fields and then an induction hypothesis per recursive field.
 */
export function buildRecursor(info: InductiveInfo, level: number): RecursorParts {
  assertUniverseLevel(level);
  if (!info.largeElim && level !== 0) {
    throw new TypeCheckError(`"${info.name}.rec" only eliminates into Prop and takes no universe level`);
  }
  const avoid = new Set<string>([info.name, `${info.name}.rec`, ...info.ctors.map((c) => c.name)]);
  for (const fv of freeVars(info.type)) avoid.add(fv);
  for (const ctor of info.ctors) {
    for (const fv of freeVars(ctor.type)) avoid.add(fv);
  }

  const fresh = namer(avoid);
  const { locals: params, body: afterParams } = openPis(info.type, fresh, info.numParams);
  const { locals: indices } = openPis(afterParams, fresh);
  const paramVars = params.map(local);
  const indexVars = indices.map(local);

  const major: Bound = { name: fresh("t"), hint: "t", type: app(constant(info.name), ...paramVars, ...indexVars) };
  const motive: Bound = { name: fresh("motive"), hint: "motive", type: close("pi", [...indices, major], sort(level)) };
  const motiveVar = local(motive);
  const recursor = constant(`${info.name}.rec`, ...(info.largeElim ? [level] : []));

  const minors: Bound[] = [];
  const shapes = info.ctors.map((ctor) => {
    let t = toTerm(ctor.type);
    for (const param of paramVars) {
      if (t.kind !== "pi") throw new Error(`malformed constructor ${ctor.name}`);
      t = instantiate(t.body, param);
    }
    const fields: Bound[] = [];
    const recursive: Array<{ field: Bound; binders: Bound[]; indices: Term[] }> = [];
    while (t.kind === "pi") {
      const field = { name: fresh(t.name), hint: t.name, type: t.type };
      fields.push(field);
      if (constants(field.type).has(info.name)) {
        const { locals: binders, body: target } = openPis(field.type, fresh);
        recursive.push({ field, binders, indices: spine(target)[1].slice(info.numParams) });
      }
      t = instantiate(t.body, local(field));
    }
    const resultIndices = spine(t)[1].slice(info.numParams);
    const hypotheses = recursive.map((r): Bound => {
      const hint = `${r.field.hint === "_" ? "a" : r.field.hint}_ih`;
      const type = close("pi", r.binders, app(motiveVar, ...r.indices, app(local(r.field), ...r.binders.map(local))));
      return { name: fresh(hint), hint, type };
    });
    const built = app(constant(ctor.name), ...paramVars, ...fields.map(local));
    const hint = shortName(info.name, ctor.name);
    minors.push({
      name: fresh(hint),
      hint,
      type: close("pi", [...fields, ...hypotheses], app(motiveVar, ...resultIndices, built)),
    });
    return { fields, recursive };
  });
  const minorVars = minors.map(local);

  const type = close("pi", [...params, motive, ...minors, ...indices, major], app(motiveVar, ...indexVars, local(major)));
  const rules = shapes.map(({ fields, recursive }, i) => {
    const hypotheses = recursive.map((r) =>
      close("lam", r.binders, app(recursor, ...paramVars, motiveVar, ...minorVars, ...r.indices, app(local(r.field), ...r.binders.map(local)))),
    );
    return close("lam", [...params, motive, ...minors, ...fields], app(minorVars[i]!, ...fields.map(local), ...hypotheses));
  });
  return Object.freeze({ type, rules: Object.freeze(rules) });
}
