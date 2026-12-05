// ── Terms ───────────────────────────────────────────────────────────────────

/** A universe. `Sort 0` is `Prop`, `Sort 1` is `Type`, `Sort (n + 1)` is `Type n`. */
export interface Sort<L extends number = number> {
  readonly kind: "sort";
  readonly level: L;
}

/** A bound variable as a de Bruijn index: 0 is the nearest enclosing binder. */
export interface BVar {
  readonly kind: "bvar";
  readonly index: number;
}

/** A free variable: a hypothesis or local constant, looked up by name in a `Context`. */
export interface FVar {
  readonly kind: "fvar";
  readonly name: string;
}

/**
 * A reference to a declaration in the environment.
 * `levels` is empty except on recursors, which take the universe of their motive.
 */
export interface Const {
  readonly kind: "const";
  readonly name: string;
  readonly levels: readonly number[];
}

/** Application of a function to one argument. `f a b` is `app(app(f, a), b)`. */
export interface App {
  readonly kind: "app";
  readonly fn: Term;
  readonly arg: Term;
}

/** `fun (name : type) => body`. `name` is only a printing hint; `body` refers to it as `bvar 0`. */
export interface Lam {
  readonly kind: "lam";
  readonly name: string;
  readonly type: Term;
  readonly body: Term;
}

/** The dependent function type `(name : type) → body`, also written `∀ name : type, body`. */
export interface Pi {
  readonly kind: "pi";
  readonly name: string;
  readonly type: Term;
  readonly body: Term;
}

/** `let name : type := value; body`. */
export interface Let {
  readonly kind: "let";
  readonly name: string;
  readonly type: Term;
  readonly value: Term;
  readonly body: Term;
}

export type Term = Sort | BVar | FVar | Const | App | Lam | Pi | Let;

// ── Contexts ────────────────────────────────────────────────────────────────

/** A hypothesis: a free variable together with its type. */
export interface Local {
  readonly name: string;
  readonly type: Term;
}

/** The hypotheses in scope, oldest first. A later type may mention earlier names. */
export type Context = readonly Local[];

// ── Declarations ────────────────────────────────────────────────────────────

export interface AxiomDecl {
  readonly kind: "axiom";
  readonly name: string;
  readonly type: Term;
}

/** A definition. The kernel unfolds it when comparing terms. */
export interface DefDecl {
  readonly kind: "def";
  readonly name: string;
  readonly type: Term;
  readonly value: Term;
}

/** A checked proof. The kernel never unfolds it. */
export interface TheoremDecl {
  readonly kind: "theorem";
  readonly name: string;
  readonly type: Term;
  readonly value: Term;
}

export interface InductiveDecl {
  readonly kind: "inductive";
  readonly name: string;
  /** `∀ params, ∀ indices, Sort level`. */
  readonly type: Term;
  readonly numParams: number;
  readonly numIndices: number;
  /** The universe the type lives in: 0 for an inductive proposition. */
  readonly level: number;
  /** Full constructor names, in declaration order. */
  readonly ctors: readonly string[];
}

export interface CtorDecl {
  readonly kind: "ctor";
  readonly name: string;
  /** `∀ params, ∀ fields, I params indices`. */
  readonly type: Term;
  readonly inductive: string;
  /** Position among the inductive's constructors. */
  readonly index: number;
  readonly numParams: number;
  readonly numFields: number;
}

/** The recursor `I.rec` generated for an inductive type. Its type depends on the universe level given. */
export interface RecDecl {
  readonly kind: "rec";
  readonly name: string;
  readonly inductive: string;
  /** True if the motive may land in any universe, so the recursor takes one level: `I.rec.{u}`. */
  readonly largeElim: boolean;
  readonly numParams: number;
  readonly numIndices: number;
  readonly numMinors: number;
}

export type Declaration = AxiomDecl | DefDecl | TheoremDecl | InductiveDecl | CtorDecl | RecDecl;

/** What `addInductive` needs: closed types that already quantify over the parameters. */
export interface InductiveSpec {
  readonly name: string;
  readonly numParams: number;
  /** `∀ params, ∀ indices, Sort level`. */
  readonly type: Term;
  /** Constructors by full name, each of type `∀ params, ∀ fields, I params indices`. */
  readonly ctors: ReadonlyArray<{ readonly name: string; readonly type: Term }>;
}
