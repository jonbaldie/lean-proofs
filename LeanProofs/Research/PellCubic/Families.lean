import Std

namespace PellCubic

/-- Multiplication by 3 + √8 in coordinates (2m+1, r). -/
def pellStep (p : Nat × Nat) : Nat × Nat :=
  (3*p.1 + 4*p.2 + 1, 2*p.1 + 3*p.2 + 1)

def doubledDefect (m r : Nat) : Int := (m : Int)*(m+1)-2*(r : Int)^2

theorem pellStep_defect (p : Nat × Nat) :
    doubledDefect (pellStep p).1 (pellStep p).2 = doubledDefect p.1 p.2 := by
  simp only [pellStep, doubledDefect, Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int]
  grind

theorem pellStep_grows (p : Nat × Nat) :
    p.2 < (pellStep p).2 ∧ (pellStep p).2 ≤ (pellStep p).1 := by
  simp only [pellStep]
  omega

def pellOrbit (seed : Nat × Nat) : Nat → Nat × Nat
  | 0 => seed
  | n+1 => pellStep (pellOrbit seed n)

theorem pellOrbit_invariants (seed : Nat × Nat) (hs : seed.2 ≤ seed.1) (n : Nat) :
    let p := pellOrbit seed n
    seed.2+n ≤ p.2 ∧ p.2 ≤ p.1 ∧ doubledDefect p.1 p.2 = doubledDefect seed.1 seed.2 := by
  induction n with
  | zero => simp [pellOrbit, hs]
  | succ n ih =>
    dsimp only at ih ⊢
    rw [pellOrbit]
    obtain ⟨hg, ho⟩ := pellStep_grows (pellOrbit seed n)
    exact ⟨by omega, ho, (pellStep_defect _).trans ih.2.2⟩

theorem unbounded_pell_family (m r N : Nat) (hm : r ≤ m) :
    ∃ m' r' : Nat, N < r' ∧ r' ≤ m' ∧ doubledDefect m' r' = doubledDefect m r := by
  obtain ⟨hg,ho,hd⟩ := pellOrbit_invariants (m,r) hm (N+1)
  exact ⟨_, _, by dsimp only at hg; omega, ho, hd⟩

theorem unbounded_negative_one (N : Nat) :
    ∃ m r : Nat, N < r ∧ r ≤ m ∧ doubledDefect m r = -2 := by
  exact unbounded_pell_family 2 2 N (by decide)

theorem unbounded_positive_one (N : Nat) :
    ∃ m r : Nat, N < r ∧ r ≤ m ∧ doubledDefect m r = 2 := by
  exact unbounded_pell_family 4 3 N (by decide)

end PellCubic
