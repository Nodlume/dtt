import { constants, equals, freeVars, freshName, hasLooseBVar, spine, toTerm } from "./term.js";
import type { TermInput } from "./term.js";
import type { Lam, Pi, Term } from "./types.js";

export interface PrintOptions {
  /**
   * Print `And a b` as `a ∧ b`, likewise `∨ ¬ ↔ ∃`, and `Nat.succ (… Nat.zero)` as a numeral.
   * Defaults to true. Turn it off to see the exact term.
   */
  readonly notation?: boolean;
  /** Use `forall`, `exists`, `->`, `<->`, `/\`, `\/` instead of the Unicode symbols. Defaults to false. */
  readonly ascii?: boolean;
}

/** Renders a term (or symbol handle) in Lean-style syntax with minimal parentheses and capture-avoiding binder names. */
export function print(term: TermInput, options: PrintOptions = {}): string {
  const root = toTerm(term);
  const globals = new Set([...constants(root), ...freeVars(root)]);
  return new Printer(options.notation ?? true, options.ascii ?? false, globals).format(root, 0, true, []);
}

// Binding strengths, matching Lean's: ↔ 20, → 25, ∨ 30, ∧ 35, ¬ 40, application above all.
const IFF = 20;
const ARROW = 25;
const OR = 30;
const AND = 35;
const NOT = 40;
const APP = 1024;
const ATOM = 1025;

/** Stands for a binder that nothing refers to; it can never equal a real name. */
const UNUSED = "";

class Printer {
  private readonly notation: boolean;
  private readonly asciiOnly: boolean;
  private readonly globals: ReadonlySet<string>;
  private readonly symbols: { forall: string; exists: string; arrow: string; iff: string; and: string; or: string };

  constructor(
    notation: boolean,
    asciiOnly: boolean,
    globals: ReadonlySet<string>,
  ) {
    this.notation = notation;
    this.asciiOnly = asciiOnly;
    this.globals = globals;
    this.symbols = asciiOnly
      ? { forall: "forall", exists: "exists", arrow: "->", iff: "<->", and: "/\\", or: "\\/" }
      : { forall: "∀", exists: "∃", arrow: "→", iff: "↔", and: "∧", or: "∨" };
  }

  /**
   * `min` is the weakest binding allowed here without parentheses. `open` says nothing follows this
   * term before the enclosing group ends; `fun`, `∀`, `∃` and `let` run to the end of their group,
   * so they go unparenthesised only where that is true. `names` holds the binders in scope, innermost last.
   */
  format(t: Term, min: number, open: boolean, names: readonly string[]): string {
    switch (t.kind) {
      case "sort":
        if (t.level === 0) return "Prop";
        if (t.level === 1) return "Type";
        return wrap(`Type ${t.level - 1}`, APP < min);
      case "bvar":
        return names[names.length - 1 - t.index] ?? `#${t.index - names.length}`;
      case "fvar":
        return t.name;
      case "const":
        if (this.notation && t.name === "Nat.zero" && t.levels.length === 0) return "0";
        return t.levels.length > 0 ? `${t.name}.{${t.levels.join(", ")}}` : t.name;
      case "app":
        return this.application(t, min, open, names);
      case "lam": {
        const binders: Array<readonly [name: string, type: Term, scope: readonly string[]]> = [];
        const scope = [...names];
        let body: Term = t;
        while (body.kind === "lam") {
          const name = this.binderName(body, scope);
          binders.push([name, body.type, [...scope]]);
          scope.push(name);
          body = body.body;
        }
        return wrap(`fun ${this.group(binders)} => ${this.format(body, 0, true, scope)}`, !open);
      }
      case "pi": {
        if (!hasLooseBVar(t.body)) {
          const left = this.format(t.type, ARROW + 1, false, names);
          return this.infix(left, this.symbols.arrow, t.body, ARROW, ARROW, min, open, [...names, UNUSED]);
        }
        const binders: Array<readonly [name: string, type: Term, scope: readonly string[]]> = [];
        const scope = [...names];
        let body: Term = t;
        while (body.kind === "pi" && hasLooseBVar(body.body)) {
          const name = this.binderName(body, scope);
          binders.push([name, body.type, [...scope]]);
          scope.push(name);
          body = body.body;
        }
        return wrap(`${this.symbols.forall} ${this.group(binders)}, ${this.format(body, 0, true, scope)}`, !open);
      }
      case "let": {
        const name = this.binderName(t, names);
        const type = this.format(t.type, 0, false, names);
        const value = this.format(t.value, 0, false, names);
        return wrap(`let ${name} : ${type} := ${value}; ${this.format(t.body, 0, true, [...names, name])}`, !open);
      }
    }
  }

  private application(t: Term, min: number, open: boolean, names: readonly string[]): string {
    const [head, args] = spine(t);
    if (this.notation && head.kind === "const" && head.levels.length === 0) {
      const numeral = this.numeral(t);
      if (numeral !== undefined) return String(numeral);
      const [a, b] = args;
      if (args.length === 2 && a && b) {
        if (head.name === "And") return this.infix(this.format(a, AND + 1, false, names), this.symbols.and, b, AND, AND, min, open, names);
        if (head.name === "Or") return this.infix(this.format(a, OR + 1, false, names), this.symbols.or, b, OR, OR, min, open, names);
        if (head.name === "Iff") return this.infix(this.format(a, IFF + 1, false, names), this.symbols.iff, b, IFF, IFF + 1, min, open, names);
        if (head.name === "Exists" && b.kind === "lam" && equals(a, b.type)) {
          const name = this.binderName(b, names);
          const type = this.format(b.type, 0, false, names);
          return wrap(`${this.symbols.exists} ${name} : ${type}, ${this.format(b.body, 0, true, [...names, name])}`, !open);
        }
      }
      if (args.length === 1 && a && head.name === "Not" && !this.asciiOnly) {
        const needsParens = NOT < min;
        return wrap(`¬${this.format(a, NOT, needsParens || open, names)}`, needsParens);
      }
    }
    const parts = [this.format(head, APP, false, names), ...args.map((arg) => this.format(arg, ATOM, false, names))];
    for (let i = 1; i < parts.length; i++) {
      // `Type 1` reads as a universe, so a numeral argument right after `Type` needs parentheses.
      if (parts[i - 1] === "Type" && /^[0-9]+$/.test(parts[i]!)) parts[i] = `(${parts[i]})`;
    }
    return wrap(parts.join(" "), APP < min);
  }

  private infix(
    left: string,
    op: string,
    right: Term,
    prec: number,
    rightMin: number,
    min: number,
    open: boolean,
    rightNames: readonly string[],
  ): string {
    const needsParens = prec < min;
    return wrap(`${left} ${op} ${this.format(right, rightMin, needsParens || open, rightNames)}`, needsParens);
  }

  /** One binder is written bare, `x : A`; several are each parenthesised, `(x : A) (y : B)`. */
  private group(binders: ReadonlyArray<readonly [name: string, type: Term, scope: readonly string[]]>): string {
    if (binders.length === 1) {
      const [name, type, scope] = binders[0]!;
      // A bare binder's type is followed by `,` or `=>`, so a type that is itself a binder needs parentheses.
      return `${name} : ${this.format(type, 0, false, scope)}`;
    }
    return binders.map(([name, type, scope]) => `(${name} : ${this.format(type, 0, true, scope)})`).join(" ");
  }

  /** `Nat.succ (Nat.succ Nat.zero)` is 2; anything else is not a numeral. */
  private numeral(t: Term): number | undefined {
    let n = 0;
    let current = t;
    while (current.kind === "app" && current.fn.kind === "const" && current.fn.name === "Nat.succ" && current.fn.levels.length === 0) {
      n++;
      current = current.arg;
    }
    return current.kind === "const" && current.name === "Nat.zero" && current.levels.length === 0 ? n : undefined;
  }

  /**
   * Picks the name to print for a binder. An unused binder prints as `_`. A used one keeps its hint
   * unless that would capture a reference in the body to a constant, a free variable or an outer binder.
   */
  private binderName(binder: Lam | Pi | Extract<Term, { kind: "let" }>, names: readonly string[]): string {
    if (!hasLooseBVar(binder.body)) return "_";
    return freshName(binder.name, (candidate) => {
      if (this.globals.has(candidate)) return true;
      return names.some((name, i) => name === candidate && hasLooseBVar(binder.body, names.length - i));
    });
  }
}

function wrap(text: string, parens: boolean): string {
  return parens ? `(${text})` : text;
}
