import Std

namespace RestrictedOverlap

abbrev Word (q : Nat) := List (Fin q)

def words (q : Nat) : Nat → List (Word q)
  | 0 => [[]]
  | n+1 => (List.finRange q).flatMap fun a => (words q n).map (a :: ·)

def size (q n : Nat) (C : Word q → Bool) := ((words q n).filter C).length

def Safe (D : List Nat) (n : Nat) (C : Word q → Bool) : Prop :=
  ∀ (s : Word q) (d : Nat), d ∈ D → n+d ≤ s.length →
    C (s.take n) = true → C ((s.drop d).take n) = true → False

def Periodic (P : Nat → Bool) (v : Nat) := ∀ i, P (i+v) = P i

def Avoids (D : List Nat) (P : Nat → Bool) :=
  ∀ i d, d ∈ D → P i = true → P (i+d) = true → False

def weight (P : Nat → Bool) (v : Nat) := ((List.range v).filter P).length

structure Packing (D : List Nat) where
  bits : Nat → Bool
  period : Nat
  positive : 0 < period
  repeats : Periodic bits period
  avoids : Avoids D bits

def Optimal (S : Packing D) :=
  ∀ R : Packing D, weight R.bits R.period * S.period ≤ weight S.bits S.period * R.period

@[simp] theorem words_length (q n : Nat) : (words q n).length = q^n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    simp [words, List.length_flatMap, List.map_const', ih,
      List.sum_replicate_nat, Nat.pow_succ, Nat.mul_comm]

@[simp] theorem mem_words {w : Word q} : w ∈ words q n ↔ w.length = n := by
  induction n generalizing w with
  | zero => cases w <;> simp [words]
  | succ n ih =>
    cases w <;> simp [words, List.mem_flatMap, List.mem_map, ih, List.mem_finRange]

theorem words_nodup (q n : Nat) : (words q n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      exact List.pairwise_map.mpr (ih.imp (by simp))
    · apply (List.nodup_finRange q).imp
      intro a b h x hx y hy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      simp [h]

end RestrictedOverlap
