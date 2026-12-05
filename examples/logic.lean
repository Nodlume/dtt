-- Lean 4 counterpart of logic.ts: the same statements and the same proof terms.

namespace DttExamples

axiom P : Prop
axiom Q : Prop
axiom R : Prop

theorem modus_ponens : P → (P → Q) → Q :=
  fun (hp : P) (hpq : P → Q) => hpq hp

theorem syllogism : (P → Q) → (Q → R) → P → R :=
  fun (hpq : P → Q) (hqr : Q → R) (hp : P) => hqr (hpq hp)

theorem and_intro : P → Q → P ∧ Q :=
  fun (hp : P) (hq : Q) => @And.intro P Q hp hq

theorem and_left : P ∧ Q → P :=
  fun h : P ∧ Q => @And.left P Q h

theorem or_inl : P → P ∨ Q :=
  fun hp : P => @Or.inl P Q hp

theorem true_trivial : True :=
  True.intro

theorem ex_falso : False → P :=
  fun h : False => @False.elim P h

theorem and_comm : P ∧ Q → Q ∧ P :=
  fun h : P ∧ Q => @And.intro Q P (@And.right P Q h) (@And.left P Q h)

theorem or_comm : P ∨ Q → Q ∨ P :=
  fun h : P ∨ Q => @Or.elim P Q (Q ∨ P) h (fun hp : P => @Or.inr Q P hp) (fun hq : Q => @Or.inl Q P hq)

theorem contrapositive : (P → Q) → ¬Q → ¬P :=
  fun (hpq : P → Q) (hnq : ¬Q) (hp : P) => hnq (hpq hp)

theorem not_not_intro : P → ¬¬P :=
  fun (hp : P) (hnp : ¬P) => hnp hp

theorem and_comm_iff : P ∧ Q ↔ Q ∧ P :=
  @Iff.intro (P ∧ Q) (Q ∧ P)
    (fun h : P ∧ Q => @And.intro Q P (@And.right P Q h) (@And.left P Q h))
    (fun h : Q ∧ P => @And.intro P Q (@And.right Q P h) (@And.left Q P h))

#check modus_ponens
#check and_comm_iff

end DttExamples
