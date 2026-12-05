-- Lean 4 counterpart of induction.ts: the same statements and the same proof terms.
-- Lean infers a recursor's universe, so `Nat.rec(0)` is written `@Nat.rec` with the motive given.

namespace DttExamples

theorem nat_refl : ∀ n : Nat, @Eq Nat n n :=
  fun n : Nat => @Eq.refl Nat n

theorem zero_add (n : Nat) : @Eq Nat (Nat.add 0 n) n :=
  @Nat.rec (fun k : Nat => @Eq Nat (Nat.add 0 k) k)
    (@Eq.refl Nat 0)
    (fun (k : Nat) (ih : @Eq Nat (Nat.add 0 k) k) => @congrArg Nat Nat (Nat.add 0 k) k Nat.succ ih)
    n

theorem succ_add (n m : Nat) : @Eq Nat (Nat.add (Nat.succ n) m) (Nat.succ (Nat.add n m)) :=
  @Nat.rec (fun k : Nat => @Eq Nat (Nat.add (Nat.succ n) k) (Nat.succ (Nat.add n k)))
    (@Eq.refl Nat (Nat.succ n))
    (fun (k : Nat) (ih : @Eq Nat (Nat.add (Nat.succ n) k) (Nat.succ (Nat.add n k))) =>
      @congrArg Nat Nat (Nat.add (Nat.succ n) k) (Nat.succ (Nat.add n k)) Nat.succ ih)
    m

theorem add_comm (n m : Nat) : @Eq Nat (Nat.add n m) (Nat.add m n) :=
  @Nat.rec (fun k : Nat => @Eq Nat (Nat.add n k) (Nat.add k n))
    (@Eq.symm Nat (Nat.add 0 n) n (zero_add n))
    (fun (k : Nat) (ih : @Eq Nat (Nat.add n k) (Nat.add k n)) =>
      @Eq.trans Nat (Nat.succ (Nat.add n k)) (Nat.succ (Nat.add k n)) (Nat.add (Nat.succ k) n)
        (@congrArg Nat Nat (Nat.add n k) (Nat.add k n) Nat.succ ih)
        (@Eq.symm Nat (Nat.add (Nat.succ k) n) (Nat.succ (Nat.add k n)) (succ_add k n)))
    m

def is_zero (n : Nat) : Prop :=
  @Nat.rec (fun _ : Nat => Prop) True (fun (_ : Nat) (_ : Prop) => False) n

theorem zero_ne_succ (n : Nat) : ¬(@Eq Nat 0 (Nat.succ n)) :=
  fun h : @Eq Nat 0 (Nat.succ n) => @Eq.subst Nat is_zero 0 (Nat.succ n) h True.intro

inductive Le (n : Nat) : Nat → Prop where
  | refl : Le n n
  | step (m : Nat) (h : Le n m) : Le n (Nat.succ m)

theorem le_two_four : Le 2 4 :=
  @Le.step 2 3 (@Le.step 2 2 (@Le.refl 2))

theorem le_trans (a b c : Nat) (h₁ : Le a b) (h₂ : Le b c) : Le a c :=
  @Le.rec b (fun (k : Nat) (_ : Le b k) => Le a k)
    h₁
    (fun (m : Nat) (_ : Le b m) (ih : Le a m) => @Le.step a m ih)
    c h₂

#check @Nat.rec
#check @Le.rec

end DttExamples
