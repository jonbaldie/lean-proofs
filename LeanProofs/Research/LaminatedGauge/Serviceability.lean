import LeanProofs.Research.LaminatedGauge.Spectrum

namespace LeanProofs.LaminatedGauge

/-- Unit-load work for a spring with rigidity `2 - loss`. -/
def leadWork (loss : Rat) : Rat := 1 / (2 - loss)

theorem leadWork_mono {u v : Rat} (huv : u ≤ v) (hv : v ≤ 1) : leadWork u ≤ leadWork v := by
  have hu : 0 < 2-u := by grind
  have hv' : 0 < 2-v := by grind
  have hvw : 0 ≤ leadWork v := by
    unfold leadWork
    apply Rat.le_of_mul_le_mul_right _ hv'
    rw [Rat.zero_mul, Rat.div_mul_cancel (Rat.ne_of_gt hv')]
    decide
  apply Rat.le_of_mul_le_mul_right _ hu
  have h := Rat.mul_le_mul_of_nonneg_left (show 2-v ≤ 2-u by grind) hvw
  unfold leadWork at h ⊢
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hv')] at h
  rwa [Rat.div_mul_cancel (Rat.ne_of_gt hu)]

/-- Two exact four-cell, two-course band records can share the same scalar report
while having opposite dispositions at the same static load-work limit. -/
theorem report_can_hide_threshold_crossing :
    ∃ P Q : Plan 3 2, UnitBands P ∧ UnitBands Q ∧
      EntranceMaximum P ((2 : Rat)/9) ∧ EntranceMaximum Q ((1 : Rat)/4) ∧
      (∀ v : Rat, v = (2 : Rat)/9 ∨ v = (1 : Rat)/4 →
        (17 : Rat)/72 - 1/72 ≤ v ∧ v ≤ (17 : Rat)/72 + 1/72) ∧
      (∀ x, Feasible P.rows x → leadWork (x (0,0)) ≤ (72 : Rat)/127) ∧
      (∃ y, Feasible Q.rows y ∧ (72 : Rat)/127 < leadWork (y (0,0))) := by
  have hp : Spectrum 3 2 ((2 : Rat)/9) := by
    refine ⟨?_,9,⟨[3,3],by decide,by decide,by decide⟩,2,?_⟩ <;> decide +kernel
  have hq : Spectrum 3 2 ((1 : Rat)/4) := by
    refine ⟨?_,4,⟨[2,2],by decide,by decide,by decide⟩,1,?_⟩ <;> decide +kernel
  obtain ⟨P,hP,hp'⟩ := entranceMaximum_realize hp
  obtain ⟨Q,hQ,hq'⟩ := entranceMaximum_realize hq
  refine ⟨P,Q,hP,hQ,hp',hq',?_,?_,?_⟩
  · intro v hv
    rcases hv with rfl | rfl <;> decide +kernel
  · intro x hx
    exact Rat.le_trans (leadWork_mono (hp'.2 x hx) (by decide +kernel))
      (by unfold leadWork; decide +kernel)
  · obtain ⟨y,hy,hyv⟩ := hq'.1
    refine ⟨y,hy,?_⟩
    rw [hyv]
    unfold leadWork
    decide +kernel

end LeanProofs.LaminatedGauge
