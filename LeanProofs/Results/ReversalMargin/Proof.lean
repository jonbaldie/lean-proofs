import Lean

namespace LeanProofs.Results.ReversalMargin

structure Stratum where
  aWins : Nat
  aTrials : Nat
  bWins : Nat
  bTrials : Nat
  aValid : aWins ≤ aTrials
  bValid : bWins ≤ bTrials
  aNonempty : 0 < aTrials
  bNonempty : 0 < bTrials
  aBetter : bWins * aTrials < aWins * bTrials

def Reversal (N g : Nat) : Prop :=
  ∃ x y : Stratum, x.aTrials + y.aTrials = N ∧
    x.bTrials + y.bTrials = N ∧
    x.aWins + y.aWins + g ≤ x.bWins + y.bWins

private theorem a_positive (s : Stratum) : 0 < s.aWins := by
  by_cases h : s.aWins = 0
  · have bad := s.aBetter
    simp [h] at bad
  · omega

private theorem b_has_failure (s : Stratum) : s.bWins < s.bTrials := by
  by_cases h : s.bWins < s.bTrials
  · exact h
  · have eq : s.bWins = s.bTrials := by have := s.bValid; omega
    have hm := Nat.mul_le_mul_left s.bTrials s.aValid
    have bad := s.aBetter
    rw [eq] at bad
    have : s.bTrials * s.aTrials < s.bTrials * s.aWins := by
      simpa [Nat.mul_comm] using bad
    omega

theorem reversal_iff (N g : Nat) (hg : 0 < g) : Reversal N g ↔ g + 4 ≤ N := by
  constructor
  · rintro ⟨x, y, ha, hb, hw⟩
    have := a_positive x
    have := a_positive y
    have := b_has_failure x
    have := b_has_failure y
    omega
  · intro h
    have hn : 2 ≤ N := by omega
    have hm : 0 < N - 1 := by omega
    let x : Stratum := ⟨1, 1, N - 2, N - 1, by omega, by omega, by omega, hm, by simp; omega⟩
    let y : Stratum := ⟨1, N - 1, 0, 1, by omega, by omega, hm, by omega, by simp⟩
    refine ⟨x, y, ?_, ?_, ?_⟩ <;> dsimp [x, y] <;> omega

end LeanProofs.Results.ReversalMargin
