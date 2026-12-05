-- Lean 4 counterpart of first_order.ts: the same statements and the same proof terms.
-- Differences: Lean marks explicit use of implicit arguments with `@`, and the namespace
-- keeps these names from colliding with Lean's own library.

namespace DttExamples

axiom Person : Type
axiom Human : Person → Prop
axiom Mortal : Person → Prop
axiom socrates : Person
axiom father : Person → Person
axiom Parent : Person → Person → Prop

axiom all_mortal : ∀ x : Person, Human x → Mortal x
axiom socrates_human : Human socrates

theorem socrates_mortal : Mortal socrates :=
  all_mortal socrates socrates_human

theorem someone_mortal : ∃ x : Person, Mortal x :=
  @Exists.intro Person (fun x : Person => Mortal x) socrates socrates_mortal

axiom father_is_parent : ∀ x : Person, Parent (father x) x

theorem everyone_has_parent : ∀ x : Person, ∃ y : Person, Parent y x :=
  fun x : Person => @Exists.intro Person (fun y : Person => Parent y x) (father x) (father_is_parent x)

theorem mortal_of_human (h : ∃ x : Person, Human x) : ∃ x : Person, Mortal x :=
  @Exists.elim Person (fun x : Person => Human x) (∃ x : Person, Mortal x) h
    (fun (x : Person) (hx : Human x) => @Exists.intro Person (fun x : Person => Mortal x) x (all_mortal x hx))

theorem not_and_of_not_or_not (p q : Prop) (h : ¬p ∨ ¬q) : ¬(p ∧ q) :=
  fun hpq : p ∧ q =>
    @Or.elim (¬p) (¬q) False h
      (fun hnp : ¬p => hnp (@And.left p q hpq))
      (fun hnq : ¬q => hnq (@And.right p q hpq))

#check socrates_mortal
#check everyone_has_parent

end DttExamples
