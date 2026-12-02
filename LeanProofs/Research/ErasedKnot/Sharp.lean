import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Real.Sqrt

namespace ErasedKnot
open Real Set Filter

noncomputable def sharpLambda : ℝ := log ((1 + √2) / 2) / log 2

noncomputable def sharpSingleGain (a b : ℝ) : ℝ :=
  negMulLog a + negMulLog b - negMulLog (a + b)

noncomputable def sharpPairGain (a b : ℝ) : ℝ :=
  negMulLog (1 - a) + negMulLog (1 - b) + negMulLog (a + b)

noncomputable def sharpGain (a b : ℝ) : ℝ :=
  sharpPairGain a b - sharpLambda * sharpSingleGain a b

private theorem log_two_pos : 0 < log (2 : ℝ) := log_pos (by norm_num)

private theorem sharpLambda_lt_one : sharpLambda < 1 := by
  apply (div_lt_iff₀ log_two_pos).2
  rw [one_mul]
  exact log_lt_log (by linarith [one_lt_sqrt_two]) (by linarith [sqrt_two_lt_three_halves])

private theorem sharpGain_comm (a b : ℝ) : sharpGain a b = sharpGain b a := by
  unfold sharpGain sharpPairGain sharpSingleGain
  rw [add_comm a b, add_comm (negMulLog a), add_comm (negMulLog (1-a))]

/-- A strict convex-then-concave slice with a stationary right endpoint has no
interior maximizers. The first or second interval may be a singleton. -/
private theorem slice_lt_max {l c m : ℝ} {F : ℝ → ℝ} (hlc : l ≤ c) (hcm : c ≤ m)
    (hF : Continuous F) (hd : ContinuousOn (deriv F) (Ioc l m))
    (hm : deriv F m = 0)
    (hconv : ∀ x ∈ Ioo l c, 0 < deriv (deriv F) x)
    (hconc : ∀ x ∈ Ioo c m, deriv (deriv F) x < 0)
    {x : ℝ} (hx : x ∈ Ioo l m) : F x < max (F l) (F m) := by
  have increasing : StrictMonoOn F (Icc c m) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hF.continuousOn
    rw [interior_Icc]
    intro y hy
    have hy' : l < y := hlc.trans_lt hy.1
    have decreasing : StrictAntiOn (deriv F) (Icc y m) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hd.mono ?_)
      · rw [interior_Icc]
        intro z hz
        exact hconc z ⟨hy.1.trans hz.1, hz.2⟩
      · exact fun z hz ↦ ⟨hy'.trans_le hz.1, hz.2⟩
    simpa only [hm] using decreasing (left_mem_Icc.mpr hy.2.le)
      (right_mem_Icc.mpr hy.2.le) hy.2
  by_cases hcx : c ≤ x
  · exact (increasing ⟨hcx, hx.2.le⟩ (right_mem_Icc.mpr hcm) hx.2).trans_le (le_max_right ..)
  have hxc : x < c := lt_of_not_ge hcx
  have strict : StrictConvexOn ℝ (Icc l c) F := by
    apply strictConvexOn_of_deriv2_pos (convex_Icc _ _) hF.continuousOn
    rwa [interior_Icc]
  let u := (c - x) / (c - l)
  let v := (x - l) / (c - l)
  have hcpos : 0 < c - l := sub_pos.mpr (hx.1.trans hxc)
  have hu : 0 < u := div_pos (sub_pos.mpr hxc) hcpos
  have hv : 0 < v := div_pos (sub_pos.mpr hx.1) hcpos
  have huv : u + v = 1 := by dsimp [u, v]; field_simp; ring
  have hrepr : u * l + v * c = x := by dsimp [u, v]; field_simp; ring
  have hmid := strict.2 (left_mem_Icc.mpr hlc) (right_mem_Icc.mpr hlc)
    (hx.1.trans hxc).ne hu hv huv
  rw [smul_eq_mul, smul_eq_mul, hrepr] at hmid
  have hcm' : F c ≤ F m := increasing.monotoneOn (left_mem_Icc.mpr hcm)
    (right_mem_Icc.mpr hcm) hcm
  apply hmid.trans_le
  calc
    u * F l + v * F c ≤ u * max (F l) (F m) + v * max (F l) (F m) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) hu.le)
        (mul_le_mul_of_nonneg_left (hcm'.trans (le_max_right ..)) hv.le)
    _ = _ := by rw [← add_mul, huv, one_mul]

private noncomputable def slice (g x : ℝ) : ℝ :=
  negMulLog (1-x) + negMulLog (1-(g-x)) + negMulLog g -
    sharpLambda * (negMulLog x + negMulLog (g-x) - negMulLog g)

private theorem slice_eq (g x : ℝ) : slice g x = sharpGain x (g-x) := by
  unfold slice sharpGain sharpPairGain sharpSingleGain
  rw [show x + (g-x) = g by ring]

private theorem slice_continuous (g : ℝ) : Continuous (slice g) := by
  unfold slice
  fun_prop

private noncomputable def sliceDeriv (g x : ℝ) : ℝ :=
  log (1-x) - log (1-(g-x)) + sharpLambda * (log x - log (g-x))

private theorem hasDerivAt_slice {g x : ℝ} (hg : g ≤ 1) (hx : x ∈ Ioo 0 g) :
    HasDerivAt (slice g) (sliceDeriv g x) x := by
  have hi : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
  have h₁ := (hasDerivAt_negMulLog (x := 1-x) (by linarith [hx.2])).comp x (hi.const_sub 1)
  have h₂ := (hasDerivAt_negMulLog (x := 1-(g-x)) (by linarith [hx.1])).comp x
    ((hi.const_sub g).const_sub 1)
  have h₃ := hasDerivAt_negMulLog hx.1.ne'
  have h₄ := (hasDerivAt_negMulLog (x := g-x) (by linarith [hx.2])).comp x (hi.const_sub g)
  have h₅ := hasDerivAt_const x (negMulLog g)
  convert ((h₁.add h₂).add h₅).sub (((h₃.add h₄).sub h₅).const_mul sharpLambda) using 1
  · rfl
  · unfold sliceDeriv
    ring

private theorem hasDerivAt_sliceDeriv {g x : ℝ} (hg : g ≤ 1) (hx : x ∈ Ioo 0 g) :
    HasDerivAt (sliceDeriv g)
      (-(1-x)⁻¹ - (1-(g-x))⁻¹ + sharpLambda * (x⁻¹ + (g-x)⁻¹)) x := by
  have hi : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
  have h₁ := (hasDerivAt_log (x := 1-x) (by linarith [hx.2])).comp x (hi.const_sub 1)
  have h₂ := (hasDerivAt_log (x := 1-(g-x)) (by linarith [hx.1])).comp x
    ((hi.const_sub g).const_sub 1)
  have h₃ := hasDerivAt_log hx.1.ne'
  have h₄ := (hasDerivAt_log (x := g-x) (by linarith [hx.2])).comp x (hi.const_sub g)
  convert (h₁.sub h₂).add ((h₃.sub h₄).const_mul sharpLambda) using 1
  · rfl
  · ring

private theorem deriv2_slice {g x : ℝ} (hg : g ≤ 1) (hx : x ∈ Ioo 0 g) :
    deriv (deriv (slice g)) x =
      (sharpLambda * g * (1-g) - (2-g-sharpLambda*g)*x*(g-x)) /
        ((1-x)*(1-(g-x))*x*(g-x)) := by
  have heq : deriv (slice g) =ᶠ[nhds x] sliceDeriv g := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (hasDerivAt_slice hg hy).deriv
  rw [heq.deriv_eq, (hasDerivAt_sliceDeriv hg hx).deriv]
  have h₁ : 1-x ≠ 0 := by linarith [hx.2]
  have h₂ : 1-(g-x) ≠ 0 := by linarith [hx.1]
  have h₃ : x ≠ 0 := hx.1.ne'
  have h₄ : g-x ≠ 0 := by linarith [hx.2]
  field_simp
  ring

private theorem slice_interior_lt {g x : ℝ} (hg : g ≤ 1) (hx : x ∈ Ioo 0 (g/2)) :
    slice g x < max (slice g 0) (slice g (g/2)) := by
  have hg₀ : 0 < g := by linarith [hx.1, hx.2]
  let N : ℝ → ℝ := fun y ↦ sharpLambda*g*(1-g) - (2-g-sharpLambda*g)*y*(g-y)
  have hcoef : 0 < 2-g-sharpLambda*g := by
    nlinarith only [mul_lt_mul_of_pos_right sharpLambda_lt_one hg₀, hg]
  have hN : StrictAntiOn N (Icc 0 (g/2)) := by
    intro u hu v hv huv
    have hprod := mul_pos (sub_pos.mpr huv) (show 0 < g-v-u by linarith [hv.2])
    dsimp [N]
    nlinarith only [mul_pos hcoef hprod]
  have hsign : ∀ y ∈ Ioo 0 (g/2),
      (0 < N y → 0 < deriv (deriv (slice g)) y) ∧
      (N y < 0 → deriv (deriv (slice g)) y < 0) := by
    intro y hy
    rw [deriv2_slice hg ⟨hy.1, by linarith [hy.2]⟩]
    have hden : 0 < (1-y)*(1-(g-y))*y*(g-y) :=
      mul_pos (mul_pos (mul_pos (by linarith [hy.2]) (by linarith [hy.1])) hy.1)
        (by linarith [hy.2])
    exact ⟨fun h ↦ div_pos h hden, fun h ↦ div_neg_of_neg_of_pos h hden⟩
  have hmid₀ : 0 ≤ g/2 := by positivity
  have hmid : g/2 ∈ Ioo 0 g := ⟨by positivity, by linarith⟩
  have hd : ContinuousOn (deriv (slice g)) (Ioc 0 (g/2)) := by
    intro y hy
    have hy' : y ∈ Ioo 0 g := ⟨hy.1, by linarith [hy.2]⟩
    have heq : deriv (slice g) =ᶠ[nhds y] sliceDeriv g := by
      filter_upwards [isOpen_Ioo.mem_nhds hy'] with z hz
      exact (hasDerivAt_slice hg hz).deriv
    exact ((hasDerivAt_sliceDeriv hg hy').continuousAt.congr_of_eventuallyEq heq).continuousWithinAt
  have hm : deriv (slice g) (g/2) = 0 := by
    rw [(hasDerivAt_slice hg hmid).deriv, sliceDeriv, show g-g/2 = g/2 by ring]
    ring
  have finish : ∀ c ∈ Icc 0 (g/2),
      (∀ y ∈ Ioo 0 c, 0 < N y) → (∀ y ∈ Ioo c (g/2), N y < 0) →
      slice g x < max (slice g 0) (slice g (g/2)) := by
    intro c hc hleft hright
    exact slice_lt_max hc.1 hc.2 (slice_continuous g) hd hm
      (fun y hy ↦ (hsign y ⟨hy.1, hy.2.trans_le hc.2⟩).1 (hleft y hy))
      (fun y hy ↦ (hsign y ⟨hc.1.trans_lt hy.1, hy.2⟩).2 (hright y hy)) hx
  by_cases hleft : N 0 ≤ 0
  · refine finish 0 ⟨le_rfl, hmid₀⟩ (fun y hy ↦ (lt_asymm hy.1 hy.2).elim) ?_
    intro y hy
    exact (hN (left_mem_Icc.mpr hmid₀) ⟨hy.1.le, hy.2.le⟩ hy.1).trans_le hleft
  by_cases hright : 0 ≤ N (g/2)
  · refine finish (g/2) ⟨hmid₀, le_rfl⟩ ?_ (fun y hy ↦ (lt_asymm hy.1 hy.2).elim)
    intro y hy
    exact hright.trans_lt (hN ⟨hy.1.le, hy.2.le⟩ (right_mem_Icc.mpr hmid₀) hy.2)
  have hnc : Continuous N := by dsimp [N]; fun_prop
  obtain ⟨c, hc, hz⟩ := intermediate_value_Icc' hmid₀ hnc.continuousOn
    ⟨le_of_not_ge hright, le_of_not_ge hleft⟩
  refine finish c hc ?_ ?_
  · intro y hy
    rw [← hz]
    exact hN ⟨hy.1.le, hy.2.le.trans hc.2⟩ hc hy.2
  · intro y hy
    rw [← hz]
    exact hN hc ⟨hc.1.trans hy.1.le, hy.2.le⟩ hy.1

/-- Each coordinate of the nondegenerate maximizing split. -/
noncomputable def sharpCenter : ℝ := (2 - √2) / 2

private theorem center_mem : sharpCenter ∈ Ioo (0 : ℝ) (1/2) := by
  constructor <;> unfold sharpCenter <;> linarith [one_lt_sqrt_two, sqrt_two_lt_three_halves]

private theorem center_ratio : sharpCenter * (1 + √2) = 1 - sharpCenter := by
  unfold sharpCenter
  nlinarith only [sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]

private theorem center_inv : (1 - sharpCenter) * √2 = 1 := by
  unfold sharpCenter
  nlinarith only [sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]

private theorem lambda_log : (1 + sharpLambda) * log 2 = log (1 + √2) := by
  rw [add_mul, one_mul, sharpLambda, div_mul_cancel₀ _ log_two_pos.ne',
    log_div (by positivity) (by norm_num)]
  ring

private theorem negMulLog_double (x : ℝ) :
    negMulLog (x+x) = 2 * negMulLog x - 2*x*log 2 := by
  rw [← two_mul x, negMulLog_mul, negMulLog_def]
  ring

private theorem center_formula (x : ℝ) :
    sharpGain x x = 2 * (binEntropy x - x * log (1 + √2)) := by
  rw [sharpGain, sharpPairGain, sharpSingleGain, negMulLog_double,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← lambda_log]
  ring

private noncomputable def tiltedEntropy (x : ℝ) : ℝ := binEntropy x - x * log (1 + √2)

private theorem tiltedEntropy_continuous : Continuous tiltedEntropy := by
  unfold tiltedEntropy
  fun_prop

private theorem deriv_tiltedEntropy {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    deriv tiltedEntropy x = log (1-x) - log (x * (1 + √2)) := by
  unfold tiltedEntropy
  rw [deriv_fun_sub (differentiableAt_binEntropy hx.1.ne' hx.2.ne) (by fun_prop),
    deriv_binEntropy, deriv_mul_const differentiableAt_fun_id, deriv_id'',
    log_mul hx.1.ne' (by positivity), one_mul]
  ring

private theorem tiltedEntropy_strictMax {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hne : x ≠ sharpCenter) : tiltedEntropy x < tiltedEntropy sharpCenter := by
  have hc₀ := center_mem.1
  have hc₁ : sharpCenter < 1 := center_mem.2.trans (by norm_num)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmono : StrictMonoOn tiltedEntropy (Icc 0 sharpCenter) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) tiltedEntropy_continuous.continuousOn
      rw [interior_Icc]
      intro y hy
      rw [deriv_tiltedEntropy ⟨hy.1, hy.2.trans hc₁⟩]
      apply sub_pos.mpr (log_lt_log (mul_pos hy.1 (by positivity)) ?_)
      have hmul := mul_lt_mul_of_pos_right hy.2 (show 0 < 1 + √2 by positivity)
      linarith only [hmul, hy.2, center_ratio]
    exact hmono ⟨hx.1, hlt.le⟩ ⟨hc₀.le, le_rfl⟩ hlt
  · have hanti : StrictAntiOn tiltedEntropy (Icc sharpCenter 1) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) tiltedEntropy_continuous.continuousOn
      rw [interior_Icc]
      intro y hy
      rw [deriv_tiltedEntropy ⟨hc₀.trans hy.1, hy.2⟩]
      apply sub_neg.mpr (log_lt_log (sub_pos.mpr hy.2) ?_)
      have hmul := mul_lt_mul_of_pos_right hy.1 (show 0 < 1 + √2 by positivity)
      linarith only [hmul, hy.1, center_ratio]
    exact hanti ⟨le_rfl, hc₁.le⟩ ⟨hgt.le, hx.2⟩ hgt

private theorem tiltedEntropy_center : 2 * tiltedEntropy sharpCenter = log 2 := by
  have hp : 0 < sharpCenter := center_mem.1
  have hq : 0 < 1-sharpCenter := by linarith [center_mem.2]
  have hlog := congrArg log center_ratio
  rw [log_mul hp.ne' (by positivity)] at hlog
  have hlog' := congrArg log center_inv
  rw [log_mul hq.ne' (by positivity), log_one, log_sqrt (by norm_num)] at hlog'
  rw [tiltedEntropy, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [negMulLog_def]
  have h := congrArg (fun z : ℝ ↦ sharpCenter * z) hlog
  nlinarith only [h, hlog']

private theorem center_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    sharpGain x x ≤ log 2 ∧ (sharpGain x x = log 2 ↔ x = sharpCenter) := by
  rw [center_formula]
  change 2 * tiltedEntropy x ≤ log 2 ∧ (2 * tiltedEntropy x = log 2 ↔ x = sharpCenter)
  by_cases he : x = sharpCenter
  · simp [he, tiltedEntropy_center]
  · have h := tiltedEntropy_strictMax hx he
    have hlt : 2 * tiltedEntropy x < log 2 := by linarith only [h, tiltedEntropy_center]
    simp [hlt.le, hlt.ne, he]

private theorem edge_formula (g : ℝ) : sharpGain 0 g = binEntropy g := by
  simp [sharpGain, sharpPairGain, sharpSingleGain,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub, add_comm]

/-- Exact maximum on a fixed-sum slice, parameterized up to exchange of the two parts. -/
theorem sharpGain_slice_envelope {g x : ℝ} (hg : g ≤ 1) (hx : x ∈ Icc 0 (g/2)) :
    let E := binEntropy g
    let C := 2 * (binEntropy (g/2) - (g/2) * log (1 + √2))
    sharpGain x (g-x) ≤ max E C ∧
      (sharpGain x (g-x) = max E C ↔ (x = 0 ∧ C ≤ E) ∨ (x = g/2 ∧ E ≤ C)) := by
  dsimp only
  have hedge : sharpGain 0 (g-0) = binEntropy g := by rw [sub_zero, edge_formula]
  have hcenter : sharpGain (g/2) (g-g/2) =
      2 * (binEntropy (g/2) - (g/2) * log (1 + √2)) := by
    rw [show g-g/2 = g/2 by ring, center_formula]
  have hstrict (h₀ : x ≠ 0) (hm : x ≠ g/2) :
      sharpGain x (g-x) < max (binEntropy g)
        (2 * (binEntropy (g/2) - (g/2) * log (1 + √2))) := by
    have h := slice_interior_lt hg ⟨hx.1.lt_of_ne h₀.symm, hx.2.lt_of_ne hm⟩
    rwa [slice_eq g x, slice_eq g 0, slice_eq g (g/2), hedge, hcenter] at h
  constructor
  · by_cases h₀ : x = 0
    · rw [h₀, hedge]; exact le_max_left ..
    by_cases hm : x = g/2
    · rw [hm, hcenter]; exact le_max_right ..
    exact (hstrict h₀ hm).le
  · constructor
    · intro he
      by_cases h₀ : x = 0
      · rw [h₀, hedge] at he
        exact Or.inl ⟨h₀, max_eq_left_iff.mp he.symm⟩
      by_cases hm : x = g/2
      · rw [hm, hcenter] at he
        exact Or.inr ⟨hm, max_eq_right_iff.mp he.symm⟩
      exact ((hstrict h₀ hm).ne he).elim
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      · rw [hedge, max_eq_left h]
      · rw [hcenter, max_eq_right h]

private theorem ordered_envelope {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hg : a+b ≤ 1) :
    sharpGain a b ≤ log 2 ∧
      (sharpGain a b = log 2 ↔ (a = 0 ∧ b = 1/2) ∨ (a = sharpCenter ∧ b = sharpCenter)) := by
  by_cases he : a = 0
  · subst a
    rw [edge_formula]
    simpa [one_div, center_mem.1.ne] using
      And.intro (binEntropy_le_log_two (p := b)) (binEntropy_eq_log_two (p := b))
  by_cases hmid : a = b
  · subst b
    have h := center_le (x := a) ⟨ha, by linarith⟩
    simpa [he] using h
  let g := a+b
  have hx : a ∈ Icc 0 (g/2) := ⟨ha, by dsimp [g]; linarith⟩
  have h := sharpGain_slice_envelope hg hx
  dsimp only at h
  rw [show g-a = b by dsimp [g]; ring] at h
  have hstrict := h.1.lt_of_ne (fun e ↦ (h.2.mp e).elim
    (fun h₀ ↦ he h₀.1) (fun hc ↦ hmid (by
      have heq : a = (a+b)/2 := hc.1
      linarith only [heq])))
  have hc : sharpGain (g/2) (g/2) ≤ log 2 :=
    (center_le ⟨ha.trans hx.2, by linarith⟩).1
  rw [center_formula] at hc
  have hlt := hstrict.trans_le (max_le binEntropy_le_log_two hc)
  have hne : ¬(a = sharpCenter ∧ b = sharpCenter) := fun heq ↦ hmid (heq.1.trans heq.2.symm)
  simp [hlt.le, hlt.ne, he, hne]

/-- Sharp upper envelope on the closed triangle. The only maximizers are two edge
midpoints and the symmetric split with coordinates `(2 - √2) / 2`. -/
theorem sharpGain_envelope {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : a+b ≤ 1) :
    sharpGain a b ≤ log 2 ∧
      (sharpGain a b = log 2 ↔ (a = 0 ∧ b = 1/2) ∨ (a = 1/2 ∧ b = 0) ∨
        (a = sharpCenter ∧ b = sharpCenter)) := by
  rcases le_total a b with hab | hba
  · have h := ordered_envelope ha hab hg
    refine ⟨h.1, h.2.trans ?_⟩
    have hno : ¬ (a = 1/2 ∧ b = 0) := by rintro ⟨rfl, rfl⟩; norm_num at hab
    simp only [hno, false_or]
  · rw [sharpGain_comm]
    have h := ordered_envelope hb hba (by linarith)
    refine ⟨h.1, h.2.trans ?_⟩
    have hno : ¬ (a = 0 ∧ b = 1/2) := by rintro ⟨rfl, rfl⟩; norm_num at hba
    simp only [hno, false_or, and_comm]

private theorem sharpLambda_lt_center : sharpLambda < sharpCenter := by
  have hs : √(2 : ℝ) < 10/7 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  have hp : 0 < (1 + √(2 : ℝ))/2 := by positivity
  have hr : (1 + √(2 : ℝ))/2 < 17/14 := by linarith only [hs]
  have h₇ : ((1 + √(2 : ℝ))/2)^7 < (2 : ℝ)^2 :=
    (pow_lt_pow_left₀ hr hp.le (by decide : 7 ≠ 0)).trans (by norm_num)
  have he := log_lt_log (pow_pos hp _) h₇
  rw [log_pow, log_pow] at he
  have hl : sharpLambda < 2/7 := (div_lt_iff₀ log_two_pos).2 (by norm_num at he ⊢; linarith only [he])
  unfold sharpCenter
  linarith only [hl, hs]

/-- The two maximizing profiles bound every signed affine entropy certificate.
`K` bounds the increment on the ordered closed triangle. -/
theorem sharp_local_entropy_ceiling {A B K : ℝ}
    (bound : ∀ a b : ℝ, 0 ≤ a → a ≤ b → a+b ≤ 1 →
      A * sharpSingleGain a b + B * sharpPairGain a b ≤ K) :
    A + 2*B ≤ ((2-sharpLambda) / log 2) * K := by
  let v := (2-√(2 : ℝ)) * log 2
  have hs : √(2 : ℝ) < 2 := sqrt_two_lt_three_halves.trans (by norm_num)
  have hv : 0 < v := mul_pos (sub_pos.mpr hs) log_two_pos
  have hsc : (2-sharpCenter) * (2-√(2 : ℝ)) = 1 := by
    unfold sharpCenter
    nlinarith only [sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
  have hweight : 0 ≤ (2-sharpLambda)*v - log 2 := by
    apply sub_nonneg.mpr
    calc
      log 2 = (2-sharpCenter) * v := by dsimp [v]; rw [← mul_assoc, hsc, one_mul]
      _ ≤ (2-sharpLambda)*v := mul_le_mul_of_nonneg_right (by linarith [sharpLambda_lt_center]) hv.le
  have edge := bound 0 (1/2) (by norm_num) (by norm_num) (by norm_num)
  have hE : sharpSingleGain 0 (1/2) = 0 := by simp [sharpSingleGain]
  have hP : sharpPairGain 0 (1/2) = log 2 := by
    have h := edge_formula (1/2 : ℝ)
    rw [sharpGain, hE, mul_zero, sub_zero, one_div, binEntropy_two_inv] at h
    simpa only [one_div] using h
  rw [hE, hP, mul_zero, zero_add] at edge
  have hcc : sharpCenter + sharpCenter ≤ 1 := by linarith [center_mem.2]
  have middle := bound sharpCenter sharpCenter center_mem.1.le le_rfl hcc
  have hV : sharpSingleGain sharpCenter sharpCenter = v := by
    unfold sharpSingleGain
    rw [negMulLog_double]
    unfold v sharpCenter
    ring
  have hM := ((sharpGain_envelope center_mem.1.le center_mem.1.le hcc).2).2
    (Or.inr (Or.inr ⟨rfl, rfl⟩))
  rw [sharpGain, hV, sub_eq_iff_eq_add] at hM
  rw [hV, hM] at middle
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ log_two_pos).2
  apply le_of_mul_le_mul_right _ hv
  have L := mul_le_mul_of_nonneg_right edge hweight
  have M := mul_le_mul_of_nonneg_right middle log_two_pos.le
  linarith only [L, M]

/-- The exact best logarithmic-growth-to-increment ratio for the local affine comparison. -/
theorem sharp_affine_ceiling_attained :
    IsGreatest {c : ℝ | ∃ A B K : ℝ, 0 < K ∧
      (∀ a b : ℝ, 0 ≤ a → a ≤ b → a+b ≤ 1 →
        A * sharpSingleGain a b + B * sharpPairGain a b ≤ K) ∧ c = (A+2*B)/K}
      ((2-sharpLambda)/log 2) := by
  constructor
  · refine ⟨-sharpLambda, 1, log 2, log_two_pos, ?_, ?_⟩
    · intro a b ha hab hg
      have h := (sharpGain_envelope ha (ha.trans hab) hg).1
      unfold sharpGain at h
      linarith only [h]
    · congr 1; ring
  · rintro c ⟨A, B, K, hK, hbound, rfl⟩
    exact (div_le_iff₀ hK).2 (sharp_local_entropy_ceiling hbound)

end ErasedKnot
