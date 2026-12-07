/**
 * Package entry point. The public API is exactly the set of names
 * re-exported below; there is no default export. Sources, in order:
 * - `./types.js`: term and declaration shapes (`Term`, `Pi`, `Lam`, `Sort`,
 *   `InductiveDecl`, ...), re-exported as types only.
 * - `./term.js`: symbol, binder and dependent-term types, plus the term
 *   builders (`pi`, `lam`, `app`, `forall`, `eq`, ...) and term utilities
 *   (`abstract`, `instantiate`, `freeVars`, `hasLooseBVar`, ...).
 * - `./print.js`: `print` and `PrintOptions`.
 * - `./kernel.js`: `Kernel`, `TypeCheckError`, `KernelHost`, `RecursorParts`.
 * - `./inductive.js`: `declareInductive`, `buildRecursor`, `InductiveInfo`.
 * - `./env.js`: `Environment` and its inductive-builder input types.
 * - `./prelude.js`: prelude definitions (`Nat`, `Eq`, `And`, `rfl`, ...),
 *   their `*Bundle` types, and `prelude` / `registerPrelude`.
 * - `./prove.js`: `prove` and `ProveOptions`.
 */

export type {
  App,
  AxiomDecl,
  BVar,
  Const,
  Context,
  CtorDecl,
  Declaration,
  DefDecl,
  FVar,
  InductiveDecl,
  InductiveSpec,
  Lam,
  Let,
  Local,
  Pi,
  RecDecl,
  Sort,
  Term,
  TheoremDecl,
} from "./types.js";

export type {
  AnySym,
  Binder0,
  Binder1,
  Binder2,
  Binder3,
  Binder4,
  Binder5,
  Binder6,
  Binder7,
  BinderEntry,
  Binders1,
  Binders2,
  Binders3,
  Binders4,
  Binders5,
  Binders6,
  Binders7,
  Binders8,
  BindersMany,
  ConstSym,
  CtorSpec,
  DeclRef,
  DepTerm0,
  DepTerm1,
  DepTerm2,
  DepTerm3,
  DepTerm4,
  DepTerm5,
  DepTerm6,
  DepTerm7,
  DepTerm8,
  DepTermN,
  FnSym,
  LargeRecRef,
  LargeRecSym,
  NamedSym,
  OpenedBinder,
  RecSym,
  SmallRecSym,
  Sym,
  SymRef,
  TermInput,
  TupleOf,
  VarSym,
} from "./term.js";

export {
  MAX_UNIVERSE_LEVEL,
  Prop,
  Type,
  abstract,
  and,
  app,
  arrow,
  constSym,
  constant,
  constants,
  ctor,
  eq,
  equals,
  exists,
  fnSym,
  forall,
  freeVars,
  freshName,
  fun,
  fvar,
  hasLooseBVar,
  iff,
  instantiate,
  isClosed,
  isHandle,
  isSym,
  lam,
  lamOver,
  largeRecSym,
  letIn,
  nat,
  neq,
  not,
  or,
  pi,
  piOver,
  smallRecSym,
  sort,
  spine,
  sym,
  toTerm,
  typeN,
  varSym,
} from "./term.js";

export { print } from "./print.js";
export type { PrintOptions } from "./print.js";

export { Kernel, TypeCheckError } from "./kernel.js";
export type { KernelHost, KernelOptions, RecursorParts } from "./kernel.js";

export { buildRecursor, declareInductive } from "./inductive.js";
export type { InductiveInfo } from "./inductive.js";

export { Environment } from "./env.js";
export type {
  CtorBuilderSpec,
  InductiveBuilderOptions,
  InductiveBundle,
  InductiveSpecInput,
} from "./env.js";

export {
  And,
  Bool,
  Eq,
  Exists,
  False,
  Iff,
  Nat,
  Not,
  Or,
  Prod,
  Sigma,
  True,
  absurd,
  congrArg,
  prelude,
  registerPrelude,
  rfl,
  trivial,
} from "./prelude.js";

export type {
  AndBundle,
  BoolBundle,
  EqBundle,
  ExistsBundle,
  FalseBundle,
  IffBundle,
  NatBundle,
  OrBundle,
  ProdBundle,
  SigmaBundle,
  TrueBundle,
} from "./prelude.js";

export { prove } from "./prove.js";
export type { ProveOptions } from "./prove.js";
