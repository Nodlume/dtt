import { describe, expect, it } from "vitest";
import {
  Bool,
  Environment,
  Eq,
  False,
  Nat,
  Prod,
  Prop,
  Sigma,
  Type,
  and,
  exists,
  nat,
  print,
  prove,
} from "./index.js";

describe("Sigma and Prod in prelude", () => {
  it("constructs and projects non-dependent Prod pairs", () => {
    const env = Environment.withPrelude();
    const pair = env.def("pair", Prod(Nat, Bool), Prod.mk(Nat, Bool, nat(3), Bool.true));
    expect(print(env.normalize(Prod.fst(Nat, Bool, pair)))).toBe("3");
    expect(print(env.normalize(Prod.snd(Nat, Bool, pair)))).toBe("Bool.true");
  });

  it("constructs and projects dependent Sigma pairs with iota reduction in types", () => {
    const env = Environment.withPrelude();
    const Page = env.axiom("Page", Type);
    const Published = env.axiom("Published", [["_", Page]], Prop);
    const p1 = env.axiom("p1", Page);
    env.axiom("h_pub", Published(p1));

    const fiber = env.def("fiber", [["_", Page]], Type, () => Prod(Page, Nat));
    const dep = env.def("dep", Sigma(Page, fiber), Sigma.mk(Page, fiber, p1, Prod.mk(Page, Nat, p1, nat(2))));
    const fst_eq = env.theorem("fst_eq", Eq(Page, Sigma.fst(Page, fiber, dep), p1), Eq.refl(Page, p1));
    const snd_num = env.theorem(
      "snd_num",
      Eq(Nat, Prod.snd(Page, Nat, Sigma.snd(Page, fiber, dep)), nat(2)),
      Eq.refl(Nat, nat(2)),
    );
    expect(env.has(fst_eq)).toBe(true);
    expect(env.has(snd_num)).toBe(true);
  });
});

describe("prove (bounded kernel-verified proof synthesizer)", () => {
  it("proves conjunctive, implicational, existential and dependent-pair goals and checks them in the kernel", () => {
    const env = Environment.withPrelude();
    const Page = env.axiom("Page", Type);
    const Tool = env.axiom("Tool", [["_", Page]], Prop);
    const BlogPost = env.axiom("BlogPost", [["_", Page]], Prop);
    const Published = env.axiom("Published", [["_", Page]], Prop);
    const linksTo = env.axiom("linksTo", [["_", Page], ["_", Page]], Prop);

    const unit_circle = env.axiom("unit_circle", Page);
    const trig_guide = env.axiom("trig_guide", Page);
    env.axiom("h_tool", Tool(unit_circle));
    env.axiom("h_post_pub", and(BlogPost(trig_guide), Published(trig_guide)));
    env.axiom("h_link", linksTo(trig_guide, unit_circle));
    env.axiom(
      "bridge_ok",
      [
        ["t", Page],
        ["b", Page],
        ["_", (t) => Tool(t)],
        ["_", (_t, b) => BlogPost(b)],
        ["_", (_t, b) => Published(b)],
        ["_", (t, b) => linksTo(b, t)],
      ],
      (t) => Eq(Page, t, t),
    );

    const existentialGoal = exists("b", Page, (b) =>
      and(BlogPost(b), Published(b), linksTo(b, unit_circle)),
    );
    const proof = env.prove(existentialGoal);
    expect(proof).not.toBeNull();
    env.check(proof!, existentialGoal);
    expect(print(proof!)).toContain("Exists.intro");

    const chainedGoal = and(
      Tool(unit_circle),
      exists("b", Page, (b) => linksTo(b, unit_circle)),
    );
    const chainedProof = prove(env, chainedGoal);
    expect(chainedProof).not.toBeNull();
    env.check(chainedProof!, chainedGoal);
  });

  it("proves implication, symmetry and modus ponens, and returns null on unprovable statements", () => {
    const env = Environment.withPrelude();
    const Page = env.axiom("Page", Type);
    const a = env.axiom("a", Page);
    const b = env.axiom("b", Page);
    const c = env.axiom("c", Page);
    env.axiom("hab", Eq(Page, a, b));
    const P = env.axiom("P", [["_", Page]], Prop);
    const Q = env.axiom("Q", [["_", Page]], Prop);
    env.axiom("rule", [["x", Page], ["_", (x) => P(x)]], (x) => Q(x));
    env.axiom("pa", P(a));

    const symGoal = Eq(Page, b, a);
    const symProof = env.prove(symGoal);
    expect(symProof).not.toBeNull();
    env.check(symProof!, symGoal);

    const mpGoal = Q(a);
    const mpProof = env.prove(mpGoal);
    expect(mpProof).not.toBeNull();
    env.check(mpProof!, mpGoal);

    expect(env.prove(False)).toBeNull();
    expect(env.prove(Q(c))).toBeNull();
  });
});
