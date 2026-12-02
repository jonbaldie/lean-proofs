import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

namespace ErasedKnot
open Real

local macro "bracket" x:term : tactic => `(tactic|
  (have lo := Real.sum_range_le_log_div (x := $x) (by norm_num) (by norm_num) 7
   have hi := Real.log_div_le_sum_range_add (x := $x) (by norm_num) (by norm_num) 7
   norm_num [Finset.sum_range_succ] at lo hi
   constructor <;> linarith))

private theorem two : 0.693147 < log 2 ∧ log 2 < 0.693148 := by bracket (1/3 : ℝ)
private theorem outer : 0.344840 < log (24/17) ∧ log (24/17) < 0.344841 := by bracket (7/41 : ℝ)
private theorem inner : 0.538996 < log (12/7) ∧ log (12/7) < 0.538997 := by bracket (5/19 : ℝ)

/-- A common increment bound for two specific realizable local split profiles already
    limits what any signed linear combination of the two entropies can certify. -/
theorem two_profile_barrier {A B K : ℝ} (hK : 0 < K)
    (edge : B * log 2 ≤ K)
    (center : A * (7/12 * log 2) + B * (17/12 * log (24/17) + 7/12 * log (12/7)) ≤ K) :
    A + 2*B < 2.4937*K := by
  let h : ℝ := 7/12 * log 2
  let j : ℝ := 17/12 * log (24/17) + 7/12 * log (12/7)
  have hl := two.1
  have hu := two.2
  have hh : 0.404335 < h := by dsimp [h]; linarith
  have hjl : 0.802937 < j := by dsimp [j]; linarith [outer.1, inner.1]
  have hju : j < 0.802941 := by dsimp [j]; linarith [outer.2, inner.2]
  have hhu : h < 0.404337 := by dsimp [h]; linarith
  have hm : 0 ≤ 2*h-j := by linarith
  have hlog : 0 < log 2 := by linarith
  have hprod : 0.404335 * 0.693147 < h * log 2 := mul_lt_mul_of_pos_right hh hlog |>.trans' (by linarith)
  have bound : log 2 + (2*h-j) < 2.4937*(h * log 2) := by linarith
  change A*h + B*j ≤ K at center
  have L := mul_le_mul_of_nonneg_right edge hm
  have M := mul_le_mul_of_nonneg_right center hlog.le
  apply lt_of_mul_lt_mul_right (a := h * log 2) _ (by positivity : 0 ≤ h * log 2)
  nlinarith only [L, M, mul_lt_mul_of_pos_right bound hK]

noncomputable def singleGain (a b : ℝ) := negMulLog a + negMulLog b - negMulLog (a+b)
noncomputable def pairGain (a b : ℝ) := negMulLog (1-a) + negMulLog (1-b) + negMulLog (a+b)

/-- Closed triangle of normalized splits with both affected old pair spans maximal.
    Boundary splits are limits of strictly interior insertions. -/
theorem local_entropy_ceiling {A B K : ℝ} (hK : 0 < K)
    (bound : ∀ a b : ℝ, 0 ≤ a → a ≤ b → a+b ≤ 1 → A*singleGain a b + B*pairGain a b ≤ K) :
    A + 2*B < 2.4937*K := by
  apply two_profile_barrier hK
  · have h := bound 0 (1/2) (by norm_num) (by norm_num) (by norm_num)
    norm_num [singleGain, pairGain, negMulLog, log_inv] at h
    rw [one_div, log_inv] at h
    linarith
  · have h := bound (7/24) (7/24) (by norm_num) (by norm_num) (by norm_num)
    have h₁ : singleGain (7/24) (7/24) = 7/12 * log 2 := by
      unfold singleGain
      have hh := negMulLog_mul 2 (7/24)
      norm_num at hh ⊢
      simp only [negMulLog] at hh ⊢
      linarith
    have h₂ : pairGain (7/24) (7/24) = 17/12*log (24/17) + 7/12*log (12/7) := by
      unfold pairGain
      norm_num [negMulLog]
      rw [show (24/17 : ℝ) = (17/24)⁻¹ by norm_num, show (12/7 : ℝ) = (7/12)⁻¹ by norm_num,
        log_inv, log_inv]
      ring
    rwa [h₁, h₂] at h

end ErasedKnot
