-- Lean 4 counterpart of natural_numbers.ts: the same statements and the same proof terms.
-- Nat, Nat.add, Nat.mul and Nat.pred are Lean's own here; the .ts file gets them from the prelude.

namespace DttExamples

#check Nat.zero
#check Nat.succ
#check Nat.succ (Nat.succ Nat.zero)

theorem zero_eq_zero : @Eq Nat 0 0 :=
  @Eq.refl Nat 0

theorem one_eq_one : @Eq Nat 1 1 :=
  @Eq.refl Nat 1

#reduce Nat.add 2 2
#reduce Nat.mul 3 4
#reduce Nat.pred 5

theorem two_add_two : @Eq Nat (Nat.add 2 2) 4 :=
  @Eq.refl Nat 4

theorem three_mul_four : @Eq Nat (Nat.mul 3 4) 12 :=
  @Eq.refl Nat 12

theorem add_zero (n : Nat) : @Eq Nat (Nat.add n 0) n :=
  @Eq.refl Nat n

theorem add_succ (n m : Nat) : @Eq Nat (Nat.add n (Nat.succ m)) (Nat.succ (Nat.add n m)) :=
  @Eq.refl Nat (Nat.succ (Nat.add n m))

end DttExamples
