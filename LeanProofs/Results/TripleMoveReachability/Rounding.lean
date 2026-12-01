import LeanProofs.Results.TripleMoveReachability.BufferSafety

namespace LeanProofs.TripleMoves.BufferSafety

/-- Nearest-integer magnitudes before and after the crossings at an integer tick.
A nonzero site of magnitude `m` has `D = 2 * m * period`. -/
def magnitude (period time : Int) (done : Prop) [Decidable done] : Int :=
  (time + period - if done then 0 else 1) / (2 * period)

def rounded (negativePass : Bool) (cut site : Nat) (period time coefficient : Int) : Int :=
  let q := magnitude period time (advanced negativePass cut site coefficient)
  if 0 < coefficient then q else if coefficient < 0 then -q else 0

def signedRound (period time coefficient : Int) (done : Prop) [Decidable done] : Int :=
  let q := magnitude period time done
  if 0 < coefficient then q else if coefficient < 0 then -q else 0

private theorem magnitude_bounds (d t : Int) (hd : 0 < d) (done : Prop) [Decidable done] :
    let e := (2 * d) * magnitude d t done - t
    (-d ≤ e ∧ e ≤ d) ∧ (e = -d → ¬ done) ∧ (e = d → done) := by
  let u := t + d - if done then 0 else 1
  have hr := Int.mul_ediv_add_emod u (2 * d)
  have h₀ := Int.emod_nonneg u (by omega : 2 * d ≠ 0)
  have h₁ := Int.emod_lt_of_pos u (by omega : 0 < 2 * d)
  change (2 * d) * (u / (2 * d)) + u % (2 * d) = u at hr
  change let e := (2 * d) * (u / (2 * d)) - t
    (-d ≤ e ∧ e ≤ d) ∧ (e = -d → ¬ done) ∧ (e = d → done)
  have hu : u = t + d - if done then 0 else 1 := rfl
  by_cases h : done <;> simp only [h, ite_true, ite_false] at hu <;> simp [h] <;> omega

/-- The doubled, denominator-scaled rounding error is between `-D` and `D`.
The extreme values identify the low and high sides of a tie. -/
theorem signedRound_bounds (D d t c : Int) (done : Prop) [Decidable done]
    (hD : 0 < D) (hd : 0 < d) (hscale : c ≠ 0 → D = 2 * (c.natAbs : Int) * d) :
    let e := 2 * (D * signedRound d t c done - t * c)
    let high := if 0 < c then done else ¬ done
    (-D ≤ e ∧ e ≤ D) ∧ (e = -D → ¬ high) ∧ (e = D → high) := by
  let q := magnitude d t done
  let r := (2 * d) * q - t
  obtain ⟨⟨h₁, h₂⟩, hlow, hhigh⟩ := magnitude_bounds d t hd done
  change -d ≤ r at h₁
  change r ≤ d at h₂
  change r = -d → _ at hlow
  change r = d → _ at hhigh
  by_cases hp : 0 < c
  · have hs : D = (2 * c) * d := by rw [hscale (by omega), Int.natAbs_of_nonneg (by omega)]
    have hq : signedRound d t c done = q := by simp [signedRound, q, hp]
    have he : 2 * (D * signedRound d t c done - t * c) = (2 * c) * r := by
      rw [hq, hs]
      dsimp [r]
      grind
    have hm : 0 < 2 * c := by omega
    simp only [he, hp, ite_true]
    rw [hs, ← Int.mul_neg]
    exact ⟨⟨Int.mul_le_mul_of_nonneg_left h₁ (by omega),
      Int.mul_le_mul_of_nonneg_left h₂ (by omega)⟩,
      fun h => hlow (Int.eq_of_mul_eq_mul_left (by omega) h),
      fun h => hhigh (Int.eq_of_mul_eq_mul_left (by omega) h)⟩
  · by_cases hn : c < 0
    · have habs : (c.natAbs : Int) = -c := by
        rw [← Int.natAbs_neg c, Int.natAbs_of_nonneg (by omega)]
      have hs : D = (2 * (-c)) * d := by rw [hscale (by omega), habs]
      have hq : signedRound d t c done = -q := by simp [signedRound, q, hp, hn]
      have he : 2 * (D * signedRound d t c done - t * c) = (2 * (-c)) * (-r) := by
        rw [hq, hs]
        dsimp [r]
        grind
      have hm : 0 < 2 * (-c) := by omega
      simp only [he, hp, ite_false]
      rw [hs, ← Int.mul_neg]
      refine ⟨⟨Int.mul_le_mul_of_nonneg_left (by omega) (by omega),
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)⟩, ?_, ?_⟩
      · intro h hnd
        exact hnd (hhigh (by have := Int.eq_of_mul_eq_mul_left (by omega : 2 * (-c) ≠ 0) h; omega))
      · intro h
        exact hlow (by have := Int.eq_of_mul_eq_mul_left (by omega : 2 * (-c) ≠ 0) h; omega)
    · have hz : c = 0 := by omega
      subst c
      simp [signedRound, show 0 ≠ D by omega, show 0 ≠ -D by omega, show 0 ≤ D by omega]

theorem rounded_bounds (negativePass : Bool) (cut site : Nat) (D d t c : Int)
    (hD : 0 < D) (hd : 0 < d) (hscale : c ≠ 0 → D = 2 * (c.natAbs : Int) * d) :
    let e := 2 * (D * rounded negativePass cut site d t c - t * c)
    (-D ≤ e ∧ e ≤ D) ∧
      (e = -D → ¬ high negativePass cut site c) ∧ (e = D → high negativePass cut site c) :=
  signedRound_bounds D d t c (advanced negativePass cut site c) hD hd hscale

theorem magnitude_step (d t : Int) (hd : 0 < d) :
    magnitude d t True = magnitude d t False ∨
      magnitude d t True = magnitude d t False + 1 := by
  simp only [magnitude, ite_true, ite_false, Int.sub_zero]
  have h₀ := Int.ediv_le_ediv (b := t + d) (by omega : 0 < 2 * d) (by omega : t + d - 1 ≤ t + d)
  have h₁ := Int.ediv_le_ediv (b := (t + d - 1) + 2 * d) (by omega : 0 < 2 * d)
    (by omega : t + d ≤ (t + d - 1) + 2 * d)
  rw [Int.add_comm (t + d - 1), Int.add_ediv_of_dvd_left (Int.dvd_refl (2 * d)),
    Int.ediv_self (by omega : 2 * d ≠ 0)] at h₁
  omega

theorem magnitude_zero (d : Int) (hd : 0 < d) (done : Prop) [Decidable done] :
    magnitude d 0 done = 0 := by
  unfold magnitude
  by_cases h : done <;> simp [h] <;> apply Int.ediv_eq_zero_of_lt <;> omega

theorem magnitude_end (d m : Int) (hd : 0 < d) (done : Prop) [Decidable done] :
    magnitude d (2 * m * d) done = m := by
  have h : 2 * m * d + d - (if done then (0 : Int) else 1) =
      m * (2 * d) + (d - if done then 0 else 1) := by
    rw [Int.mul_comm 2 m, Int.mul_assoc, Int.add_sub_assoc]
  rw [magnitude, h, Int.mul_add_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt, Int.add_zero] <;>
    by_cases h' : done <;> simp [h'] <;> omega

theorem magnitude_nonneg (d t : Int) (hd : 0 < d) (ht : 0 ≤ t)
    (done : Prop) [Decidable done] : 0 ≤ magnitude d t done := by
  unfold magnitude
  by_cases h : done <;> simp [h] <;> apply Int.ediv_nonneg <;> omega

end LeanProofs.TripleMoves.BufferSafety
