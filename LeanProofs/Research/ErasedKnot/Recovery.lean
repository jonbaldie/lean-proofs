import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith

/-! Exact recovery of real-valued 1-Lipschitz functions from noiseless samples. -/

namespace ErasedKnot

open Metric

variable {X : Type*} [MetricSpace X]

/-- An unrestricted deterministic algorithm receives only the values at the surviving sites. -/
abbrev Recovery (S : Finset X) := (↥(S : Set X) → ℝ) → X → ℝ

def samples (S : Finset X) (f : X → ℝ) : ↥(S : Set X) → ℝ := fun y => f y

def PointwiseBound (S : Finset X) (A : Recovery S) (x : X) (r : ℝ) : Prop :=
  ∀ f : X → ℝ, LipschitzWith 1 f → |A (samples S f) x - f x| ≤ r

def UniformBound (S : Finset X) (A : Recovery S) (r : ℝ) : Prop :=
  ∀ x, PointwiseBound S A x r

private theorem exists_nearest (S : Finset X) (hS : S.Nonempty) (x : X) :
    ∃ y : ↥(S : Set X), infDist x (S : Set X) = dist x y := by
  obtain ⟨y, hy, heq⟩ := S.finite_toSet.isCompact.exists_infDist_eq_dist
    (Finset.coe_nonempty.mpr hS) x
  exact ⟨⟨y, hy⟩, heq⟩

noncomputable def nearestRecovery (S : Finset X) (hS : S.Nonempty) : Recovery S :=
  fun data x => data (exists_nearest S hS x).choose

theorem nearest_pointwise (S : Finset X) (hS : S.Nonempty) (x : X) :
    PointwiseBound S (nearestRecovery S hS) x (infDist x (S : Set X)) := by
  intro f hf
  let y := (exists_nearest S hS x).choose
  have hy : infDist x (S : Set X) = dist x y := (exists_nearest S hS x).choose_spec
  change |f y - f x| ≤ _
  rw [hy, dist_comm x (y : X), ← Real.dist_eq]
  simpa using hf.dist_le_mul y x

theorem pointwise_lower (S : Finset X) (A : Recovery S) {x : X} {r : ℝ}
    (hA : PointwiseBound S A x r) : infDist x (S : Set X) ≤ r := by
  let d : X → ℝ := fun z => infDist z (S : Set X)
  have hd : LipschitzWith 1 d := lipschitz_infDist_pt _
  have hn : LipschitzWith 1 (fun z => -d z) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    simpa [Real.dist_eq, neg_sub_neg, abs_sub_comm] using hd.dist_le_mul u v
  have hp : samples S d = 0 := by
    funext y
    exact infDist_zero_of_mem y.property
  have hm : samples S (fun z => -d z) = 0 := by
    funext y
    change -d y = 0
    rw [show d y = 0 from infDist_zero_of_mem y.property, neg_zero]
  have h₁ := hA d hd
  have h₂ := hA (fun z => -d z) hn
  rw [hp] at h₁
  rw [hm] at h₂
  change |A 0 x - -d x| ≤ r at h₂
  have hl := (abs_le.mp h₁).1
  have hu := (abs_le.mp h₂).2
  change d x ≤ r
  linarith

/-- Exact pointwise minimax error; the minimum is attained by nearest-site recovery. -/
theorem pointwise_minimax (S : Finset X) (hS : S.Nonempty) (x : X) :
    IsLeast {r | ∃ A : Recovery S, PointwiseBound S A x r} (infDist x (S : Set X)) :=
  ⟨⟨nearestRecovery S hS, nearest_pointwise S hS x⟩,
    fun _ ⟨A, hA⟩ => pointwise_lower S A hA⟩

/-- This handles even metric spaces with no finite uniform recovery bound. -/
theorem uniform_bound_iff (S : Finset X) (hS : S.Nonempty) (r : ℝ) :
    (∃ A : Recovery S, UniformBound S A r) ↔ ∀ x, infDist x (S : Set X) ≤ r := by
  constructor
  · rintro ⟨A, hA⟩ x
    exact pointwise_lower S A (hA x)
  · intro hr
    refine ⟨nearestRecovery S hS, fun x f hf => ?_⟩
    exact (nearest_pointwise S hS x f hf).trans (hr x)

/-- On bounded spaces the uniform minimax error is the covering radius. -/
theorem uniform_minimax (S : Finset X) (hS : S.Nonempty)
    (hb : BddAbove (Set.range fun x : X => infDist x (S : Set X))) :
    IsLeast {r | ∃ A : Recovery S, UniformBound S A r}
      (⨆ x : X, infDist x (S : Set X)) := by
  let : Nonempty X := ⟨hS.choose⟩
  refine ⟨(uniform_bound_iff S hS _).mpr (le_ciSup hb), ?_⟩
  intro r hr
  exact ciSup_le (uniform_bound_iff S hS r |>.mp hr)

section Circle

open Set

/-- Real lifts of the knots, repeated with period one. -/
def lifts (S : Finset UnitAddCircle) : Set ℝ := {x | (x : UnitAddCircle) ∈ S}

private theorem coe_add_int (x : ℝ) (n : ℤ) : ((x + n : ℝ) : UnitAddCircle) = x := by
  change (QuotientAddGroup.mk (x + (n : ℝ)) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk x
  rw [QuotientAddGroup.eq_iff_sub_mem]
  change x + (n : ℝ) - x ∈ AddSubgroup.zmultiples (1 : ℝ)
  rw [add_sub_cancel_left]
  exact ⟨n, by simp [zsmul_eq_mul]⟩

private theorem eq_add_int_of_coe_eq {x t : ℝ} (h : (x : UnitAddCircle) = t) :
    ∃ n : ℤ, x = t + n := by
  change (QuotientAddGroup.mk x : AddCircle (1 : ℝ)) = QuotientAddGroup.mk t at h
  rw [QuotientAddGroup.eq_iff_sub_mem] at h
  obtain ⟨n, hn⟩ := h
  simp only [zsmul_eq_mul, mul_one] at hn
  exact ⟨n, by linarith⟩

private theorem finite_lifts_Icc (S : Finset UnitAddCircle) (a b : ℝ) :
    (lifts S ∩ Icc a b).Finite := by
  let rep (y : UnitAddCircle) : ℝ := AddCircle.equivIco (1 : ℝ) 0 y
  let F (y : UnitAddCircle) : Set ℝ :=
    (fun n : ℤ => rep y + n) '' Icc ⌈a - rep y⌉ ⌊b - rep y⌋
  have hF : (⋃ y ∈ (S : Set UnitAddCircle), F y).Finite :=
    S.finite_toSet.biUnion fun _ _ => (finite_Icc _ _).image _
  apply hF.subset
  rintro x ⟨hx, ha, hb⟩
  change (x : UnitAddCircle) ∈ S at hx
  let y : UnitAddCircle := x
  have hr : (rep y : UnitAddCircle) = y := AddCircle.coe_equivIco
  obtain ⟨n, hn⟩ := eq_add_int_of_coe_eq hr.symm
  apply mem_iUnion₂.mpr
  refine ⟨y, hx, n, ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩, hn.symm⟩ <;> linarith

private theorem exists_lift_le (S : Finset UnitAddCircle) (hS : S.Nonempty) (x : ℝ) :
    ∃ a ∈ lifts S, a ≤ x := by
  obtain ⟨y, hy⟩ := hS
  let a := AddCircle.equivIco (1 : ℝ) (x - 1) y
  refine ⟨a, ?_, by linarith [a.2.2]⟩
  change (a : UnitAddCircle) ∈ S
  rwa [AddCircle.coe_equivIco]

private theorem exists_lift_gt (S : Finset UnitAddCircle) (hS : S.Nonempty) (x : ℝ) :
    ∃ b ∈ lifts S, x < b := by
  obtain ⟨y, hy⟩ := hS
  let b := AddCircle.equivIoc (1 : ℝ) x y
  refine ⟨b, ?_, b.2.1⟩
  change (b : UnitAddCircle) ∈ S
  rwa [AddCircle.coe_equivIoc]

/-- Consecutive endpoints in the periodic lift; a singleton has one full-period gap. -/
def CyclicGap (S : Finset UnitAddCircle) (a b : ℝ) : Prop :=
  a < b ∧ a ∈ lifts S ∧ b ∈ lifts S ∧ ∀ z ∈ Ioo a b, z ∉ lifts S

def GapLengths (S : Finset UnitAddCircle) : Set ℝ :=
  {d | ∃ a b, CyclicGap S a b ∧ d = b - a}

private theorem next_lift (S : Finset UnitAddCircle) (hS : S.Nonempty) (x : ℝ) :
    ∃ b, IsLeast (lifts S ∩ Ioi x) b := by
  obtain ⟨t, ht, hxt⟩ := exists_lift_gt S hS x
  have hf : (lifts S ∩ Ioc x t).Finite :=
    (finite_lifts_Icc S x t).subset (inter_subset_inter_right _ Ioc_subset_Icc_self)
  obtain ⟨b, hb₀⟩ := hf.exists_minimal ⟨t, ht, hxt, le_rfl⟩
  obtain ⟨hb, hmin⟩ := minimal_iff_isLeast.mp hb₀
  refine ⟨b, ⟨hb.1, hb.2.1⟩, ?_⟩
  intro z hz
  by_cases hzt : z ≤ t
  · exact hmin ⟨hz.1, hz.2, hzt⟩
  · exact hb.2.2.trans (le_of_not_ge hzt)

private theorem prev_lift (S : Finset UnitAddCircle) (hS : S.Nonempty) (x : ℝ) :
    ∃ a, IsGreatest (lifts S ∩ Iic x) a := by
  obtain ⟨t, ht, htx⟩ := exists_lift_le S hS x
  obtain ⟨a, ha₀⟩ := (finite_lifts_Icc S t x).exists_maximal ⟨t, ht, le_rfl, htx⟩
  obtain ⟨ha, hmax⟩ := maximal_iff_isGreatest.mp ha₀
  refine ⟨a, ⟨ha.1, ha.2.2⟩, ?_⟩
  intro z hz
  by_cases htz : t ≤ z
  · exact hmax ⟨hz.1, htz, hz.2⟩
  · exact (le_of_not_ge htz).trans ha.2.1

private theorem bracket (S : Finset UnitAddCircle) (hS : S.Nonempty) (x : ℝ) :
    ∃ a b, CyclicGap S a b ∧ a ≤ x ∧ x < b := by
  obtain ⟨a, ha, hamax⟩ := prev_lift S hS x
  obtain ⟨b, hb, hbmin⟩ := next_lift S hS x
  refine ⟨a, b, ⟨ha.2.trans_lt hb.2, ha.1, hb.1, ?_⟩, ha.2, hb.2⟩
  intro z hz hzs
  rcases le_or_gt z x with hzx | hxz
  · exact (not_le_of_gt hz.1) (hamax ⟨hzs, hzx⟩)
  · exact (not_le_of_gt hz.2) (hbmin ⟨hzs, hxz⟩)

private theorem dist_coe_eq (x y : ℝ) :
    dist (x : UnitAddCircle) (y : UnitAddCircle) = |x - y - round (x - y)| := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
  exact UnitAddCircle.norm_eq

private theorem dist_coe_le (x y : ℝ) :
    dist (x : UnitAddCircle) (y : UnitAddCircle) ≤ |x - y| := by
  simpa [dist_coe_eq] using round_le (x - y) 0

private theorem exists_closest_lift (x : ℝ) (y : UnitAddCircle) :
    ∃ t : ℝ, (t : UnitAddCircle) = y ∧ |x - t| = dist (x : UnitAddCircle) y := by
  let v : ℝ := AddCircle.equivIco (1 : ℝ) 0 y
  have hv : (v : UnitAddCircle) = y := AddCircle.coe_equivIco
  refine ⟨v + (round (x - v) : ℤ), (coe_add_int _ _).trans hv, ?_⟩
  rw [← hv, dist_coe_eq, sub_add_eq_sub_sub]

/-- Inside a cyclic gap the distance to the knots is the lesser of the distances to its ends. -/
theorem infDist_on_gap {S : Finset UnitAddCircle} {a b x : ℝ}
    (hg : CyclicGap S a b) (ha : a ≤ x) (hb : x ≤ b) :
    infDist (x : UnitAddCircle) (S : Set UnitAddCircle) = min (x - a) (b - x) := by
  obtain ⟨hab, haS, hbS, hclear⟩ := hg
  apply le_antisymm
  · apply le_min
    · have hd := (infDist_le_dist_of_mem (x := (x : UnitAddCircle))
          (show (a : UnitAddCircle) ∈ (S : Set UnitAddCircle) from haS)).trans (dist_coe_le x a)
      simpa [abs_of_nonneg (sub_nonneg.mpr ha)] using hd
    · have hd := (infDist_le_dist_of_mem (x := (x : UnitAddCircle))
          (show (b : UnitAddCircle) ∈ (S : Set UnitAddCircle) from hbS)).trans (dist_coe_le x b)
      simpa [abs_of_nonpos (sub_nonpos.mpr hb)] using hd
  · obtain ⟨y, hy⟩ := exists_nearest S ⟨(a : UnitAddCircle), haS⟩ (x : UnitAddCircle)
    obtain ⟨t, ht, hdt⟩ := exists_closest_lift x y
    have htS : t ∈ lifts S := by
      change (t : UnitAddCircle) ∈ S
      rw [ht]
      exact y.property
    rw [hy, ← hdt]
    by_cases hat : a < t
    · have hbt : b ≤ t := le_of_not_gt fun htb => hclear t ⟨hat, htb⟩ htS
      apply (min_le_right _ _).trans
      exact (show b - x ≤ -(x - t) by linarith).trans (neg_le_abs _)
    · apply (min_le_left _ _).trans
      exact (sub_le_sub_left (le_of_not_gt hat) x).trans (le_abs_self _)

private theorem midpoint_infDist {S : Finset UnitAddCircle} {a b : ℝ} (hg : CyclicGap S a b) :
    infDist (((a + b) / 2 : ℝ) : UnitAddCircle) (S : Set UnitAddCircle) = (b - a) / 2 := by
  have hab := hg.1
  rw [infDist_on_gap hg (by linarith) (by linarith),
    show (a + b) / 2 - a = (b - a) / 2 by ring,
    show b - (a + b) / 2 = (b - a) / 2 by ring, min_self]

/-- A largest cyclic gap exists, and half its length is the attained covering radius. -/
theorem exists_largest_gap (S : Finset UnitAddCircle) (hS : S.Nonempty) :
    ∃ D, IsGreatest (GapLengths S) D ∧
      IsGreatest (range fun x : UnitAddCircle => infDist x (S : Set UnitAddCircle)) (D / 2) := by
  let f (x : UnitAddCircle) := infDist x (S : Set UnitAddCircle)
  have hc : Continuous f := (lipschitz_infDist_pt _).continuous
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn (f := f) univ_nonempty hc.continuousOn
  let t : ℝ := AddCircle.equivIco (1 : ℝ) 0 x
  have ht : (t : UnitAddCircle) = x := AddCircle.coe_equivIco
  obtain ⟨a, b, hg, ha, hb⟩ := bracket S hS t
  have hxt : f x = min (t - a) (b - t) := ht ▸ infDist_on_gap hg ha hb.le
  have hle : f x ≤ (b - a) / 2 := by
    have h₁ := min_le_left (t - a) (b - t)
    have h₂ := min_le_right (t - a) (b - t)
    linarith
  have hge : (b - a) / 2 ≤ f x := by
    rw [← midpoint_infDist hg]
    exact hx (mem_univ _)
  refine ⟨b - a, ⟨⟨a, b, hg, rfl⟩, ?_⟩, ⟨⟨x, le_antisymm hle hge⟩, ?_⟩⟩
  · rintro d ⟨u, v, huv, rfl⟩
    have hm : f (((u + v) / 2 : ℝ) : UnitAddCircle) ≤ f x := hx (mem_univ _)
    rw [show f (((u + v) / 2 : ℝ) : UnitAddCircle) = (v - u) / 2 from midpoint_infDist huv] at hm
    linarith
  · rintro d ⟨y, rfl⟩
    exact (show f y ≤ f x from hx (mem_univ _)).trans hle

/-- Uniform recovery on the circle after any fixed known surviving set. -/
theorem circle_uniform_minimax (S : Finset UnitAddCircle) (hS : S.Nonempty) {D : ℝ}
    (hD : IsGreatest (GapLengths S) D) :
    IsLeast {r | ∃ A : Recovery S, UniformBound S A r} (D / 2) := by
  obtain ⟨E, hE, hR⟩ := exists_largest_gap S hS
  rw [hD.unique hE]
  refine ⟨(uniform_bound_iff S hS _).mpr (fun x => hR.2 (mem_range_self x)), ?_⟩
  intro r hr
  obtain ⟨x, hx⟩ := hR.1
  rw [← hx]
  exact (uniform_bound_iff S hS _).mp hr x

open scoped Classical

/-- One rule for each known erased site, with only surviving values as its data. -/
abbrev ErasureRecovery (S : Finset UnitAddCircle) :=
  (e : ↥(S : Set UnitAddCircle)) → Recovery (S.erase e)

def ErasureBound (S : Finset UnitAddCircle) (A : ErasureRecovery S) (r : ℝ) : Prop :=
  ∀ e : ↥(S : Set UnitAddCircle), UniformBound (S.erase e) (A e) r

/-- Lengths of arcs made up of two consecutive cyclic gaps. -/
def TwoGapLengths (S : Finset UnitAddCircle) : Set ℝ :=
  {d | ∃ a c b, CyclicGap S a c ∧ CyclicGap S c b ∧ d = b - a}

private theorem mem_lifts_erase {S : Finset UnitAddCircle} {e : UnitAddCircle} {t : ℝ} :
    t ∈ lifts (S.erase e) ↔ (t : UnitAddCircle) ≠ e ∧ t ∈ lifts S := Finset.mem_erase

private theorem gap_le_period {S : Finset UnitAddCircle} {a b : ℝ} (hg : CyclicGap S a b) :
    b ≤ a + 1 := by
  have ha₁ : a + 1 ∈ lifts S := by
    change ((a + 1 : ℝ) : UnitAddCircle) ∈ S
    rw [AddCircle.coe_add_period]
    exact hg.2.1
  exact le_of_not_gt fun hb => hg.2.2.2 _ ⟨by linarith, hb⟩ ha₁

private theorem gap_lt_period {S : Finset UnitAddCircle} (hS : 1 < S.card) {a b : ℝ}
    (hg : CyclicGap S a b) : b < a + 1 := by
  obtain ⟨p, q, hp, hq, hpq⟩ := Finset.one_lt_card_iff.mp hS
  have hex : ∃ y ∈ S, y ≠ (a : UnitAddCircle) := by
    by_cases h : p = (a : UnitAddCircle)
    · exact ⟨q, hq, fun hq' => hpq (h.trans hq'.symm)⟩
    · exact ⟨p, hp, h⟩
  obtain ⟨y, hy, hyne⟩ := hex
  let t := AddCircle.equivIco (1 : ℝ) a y
  have ht : (t : UnitAddCircle) = y := AddCircle.coe_equivIco
  have hat : a < (t : ℝ) := t.property.1.lt_of_ne fun h =>
    hyne (ht.symm.trans (congrArg (fun x : ℝ => (x : UnitAddCircle)) h.symm))
  have htS : (t : ℝ) ∈ lifts S := by
    change (t : UnitAddCircle) ∈ S
    rwa [ht]
  have hbt : b ≤ (t : ℝ) := le_of_not_gt fun htb => hg.2.2.2 _ ⟨hat, htb⟩ htS
  exact hbt.trans_lt t.property.2

private theorem coe_ne_of_gap {S : Finset UnitAddCircle} (hS : 1 < S.card) {a b : ℝ}
    (hg : CyclicGap S a b) : (a : UnitAddCircle) ≠ b := by
  intro hab
  exact hg.1.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ))
    ⟨le_rfl, lt_add_of_pos_right _ zero_lt_one⟩ ⟨hg.1.le, gap_lt_period hS hg⟩).mp hab)

/-- Erasing the shared endpoint merges two consecutive gaps into a single gap. -/
theorem merge_at_erasure {S : Finset UnitAddCircle} (hS : 1 < S.card) {a c b : ℝ}
    (h₁ : CyclicGap S a c) (h₂ : CyclicGap S c b) : CyclicGap (S.erase (c : UnitAddCircle)) a b := by
  refine ⟨h₁.1.trans h₂.1,
    mem_lifts_erase.mpr ⟨coe_ne_of_gap hS h₁, h₁.2.1⟩,
    mem_lifts_erase.mpr ⟨(coe_ne_of_gap hS h₂).symm, h₂.2.2.1⟩, ?_⟩
  intro z hz hzS
  obtain ⟨hzne, hzS⟩ := mem_lifts_erase.mp hzS
  rcases lt_trichotomy z c with h | rfl | h
  · exact h₁.2.2.2 z ⟨hz.1, h⟩ hzS
  · exact hzne rfl
  · exact h₂.2.2.2 z ⟨h, hz.2⟩ hzS

private theorem gap_after_erasure_cases {S : Finset UnitAddCircle} {e : UnitAddCircle} {a b : ℝ}
    (hg : CyclicGap (S.erase e) a b) :
    CyclicGap S a b ∨ ∃ c : ℝ, (c : UnitAddCircle) = e ∧ CyclicGap S a c ∧ CyclicGap S c b := by
  have ha := (mem_lifts_erase.mp hg.2.1).2
  have hb := (mem_lifts_erase.mp hg.2.2.1).2
  by_cases hclear : ∀ z ∈ Ioo a b, z ∉ lifts S
  · exact Or.inl ⟨hg.1, ha, hb, hclear⟩
  push Not at hclear
  obtain ⟨c, hc, hcS⟩ := hclear
  have he {z : ℝ} (hz : z ∈ Ioo a b) (hzS : z ∈ lifts S) : (z : UnitAddCircle) = e :=
    Classical.not_not.mp fun hne => hg.2.2.2 z hz (mem_lifts_erase.mpr ⟨hne, hzS⟩)
  have hec := he hc hcS
  have hunique {z : ℝ} (hz : z ∈ Ioo a b) (hzS : z ∈ lifts S) : z = c :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := a)
      ⟨hz.1.le, hz.2.trans_le (gap_le_period hg)⟩
      ⟨hc.1.le, hc.2.trans_le (gap_le_period hg)⟩).mp ((he hz hzS).trans hec.symm)
  exact Or.inr ⟨c, hec,
    ⟨hc.1, ha, hcS, fun z hz hzS => hz.2.ne (hunique ⟨hz.1, hz.2.trans hc.2⟩ hzS)⟩,
    ⟨hc.2, hcS, hb, fun z hz hzS => hz.1.ne (hunique ⟨hc.1.trans hz.1, hz.2⟩ hzS).symm⟩⟩

private theorem erase_nonempty_of_card {S : Finset UnitAddCircle} (hS : 1 < S.card)
    (e : ↥(S : Set UnitAddCircle)) : (S.erase e).Nonempty :=
  (Finset.erase_nonempty e.property).mpr (Finset.one_lt_card_iff_nontrivial.mp hS)

private theorem extend_gap {S : Finset UnitAddCircle} {a b : ℝ} (hg : CyclicGap S a b) :
    ∃ c, CyclicGap S b c := by
  obtain ⟨c, hc, hmin⟩ := next_lift S ⟨(b : UnitAddCircle), hg.2.2.1⟩ b
  exact ⟨c, hc.2, hg.2.2.1, hc.1, fun z hz hzS => hz.2.not_ge (hmin ⟨hzS, hz.1⟩)⟩

/-- The largest survivor gap over all erasures is precisely the largest two-gap span. -/
theorem exists_largest_two_gap (S : Finset UnitAddCircle) (hS : 1 < S.card) :
    ∃ D, IsGreatest (TwoGapLengths S) D ∧
      (∀ e : ↥(S : Set UnitAddCircle), ∀ d ∈ GapLengths (S.erase e), d ≤ D) ∧
      ∃ e : ↥(S : Set UnitAddCircle), IsGreatest (GapLengths (S.erase e)) D := by
  have hs : S.Nonempty := Finset.card_pos.mp (lt_trans Nat.zero_lt_one hS)
  have hgap (e : ↥(S : Set UnitAddCircle)) : ∃ D, IsGreatest (GapLengths (S.erase e)) D := by
    obtain ⟨D, hD, -⟩ := exists_largest_gap _ (erase_nonempty_of_card hS e)
    exact ⟨D, hD⟩
  let d (e : ↥(S : Set UnitAddCircle)) : ℝ := (hgap e).choose
  have hd (e : ↥(S : Set UnitAddCircle)) : IsGreatest (GapLengths (S.erase e)) (d e) :=
    (hgap e).choose_spec
  obtain ⟨e₀, he₀⟩ := hs
  obtain ⟨D, hD⟩ := (finite_range d).exists_maximal ⟨d ⟨e₀, he₀⟩, mem_range_self _⟩
  obtain ⟨⟨e, rfl⟩, hmax⟩ := maximal_iff_isGreatest.mp hD
  have hall (e' : ↥(S : Set UnitAddCircle)) (v : ℝ) (hv : v ∈ GapLengths (S.erase e')) :
      v ≤ d e := ((hd e').2 hv).trans (hmax (mem_range_self e'))
  have hpair : ∀ v ∈ TwoGapLengths S, v ≤ d e := by
    rintro v ⟨a, c, b, h₁, h₂, rfl⟩
    exact hall ⟨(c : UnitAddCircle), h₁.2.2.1⟩ _ ⟨a, b, merge_at_erasure hS h₁ h₂, rfl⟩
  refine ⟨d e, ⟨?_, hpair⟩, hall, e, hd e⟩
  obtain ⟨a, b, hab, heq⟩ := (hd e).1
  rcases gap_after_erasure_cases hab with h | ⟨c, -, hac, hcb⟩
  · obtain ⟨c, hbc⟩ := extend_gap h
    have hc := hpair (c - a) ⟨a, b, c, h, hbc, rfl⟩
    linarith [hbc.1]
  · exact ⟨a, c, b, hac, hcb, heq⟩

/-- With one known adversarial erasure the uniform minimax error is half the largest
sum of two consecutive gaps. This includes the two-site case. -/
theorem adversarial_uniform_minimax (S : Finset UnitAddCircle) (hS : 1 < S.card) {D : ℝ}
    (hD : IsGreatest (TwoGapLengths S) D) :
    IsLeast {r | ∃ A : ErasureRecovery S, ErasureBound S A r} (D / 2) := by
  obtain ⟨E, hE, hall, e, he⟩ := exists_largest_two_gap S hS
  rw [hD.unique hE]
  constructor
  · refine ⟨fun i => nearestRecovery _ (erase_nonempty_of_card hS i), ?_⟩
    intro i x f hf
    obtain ⟨G, hG, hR⟩ := exists_largest_gap _ (erase_nonempty_of_card hS i)
    exact (nearest_pointwise _ _ x f hf).trans
      ((hR.2 (mem_range_self x)).trans (by linarith [hall i G hG.1]))
  · rintro r ⟨A, hA⟩
    exact (circle_uniform_minimax _ (erase_nonempty_of_card hS e) he).2 ⟨A e, hA e⟩

/-- Pointwise minimax under the worst single erasure, with the erased site revealed. -/
theorem adversarial_pointwise_minimax (S : Finset UnitAddCircle) (hS : 1 < S.card)
    (x : UnitAddCircle) :
    ∃ R, IsGreatest (range fun e : ↥(S : Set UnitAddCircle) =>
        infDist x (S.erase e : Set UnitAddCircle)) R ∧
      IsLeast {r | ∃ A : ErasureRecovery S, ∀ e : ↥(S : Set UnitAddCircle),
        PointwiseBound (S.erase e) (A e) x r} R := by
  let d (e : ↥(S : Set UnitAddCircle)) := infDist x (S.erase e : Set UnitAddCircle)
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (lt_trans Nat.zero_lt_one hS)
  obtain ⟨R, hR₀⟩ := (finite_range d).exists_maximal ⟨d ⟨e₀, he₀⟩, mem_range_self _⟩
  have hR := maximal_iff_isGreatest.mp hR₀
  refine ⟨R, hR, ⟨?_, ?_⟩⟩
  · refine ⟨fun e => nearestRecovery _ (erase_nonempty_of_card hS e), fun e f hf => ?_⟩
    exact (nearest_pointwise _ _ x f hf).trans (hR.2 (mem_range_self e))
  · rintro r ⟨A, hA⟩
    obtain ⟨e, rfl⟩ := hR.1
    exact pointwise_lower _ (A e) (hA e)

private noncomputable def representative (y : UnitAddCircle) : ℝ :=
  AddCircle.equivIco (1 : ℝ) 0 y

private theorem coe_representative (y : UnitAddCircle) : (representative y : UnitAddCircle) = y :=
  AddCircle.coe_equivIco

theorem periodic_pullback (f : UnitAddCircle → ℝ) :
    Function.Periodic (fun t : ℝ => f (t : UnitAddCircle)) 1 := by
  intro t
  change f ((t + 1 : ℝ) : UnitAddCircle) = f (t : UnitAddCircle)
  rw [AddCircle.coe_add_period]

theorem lipschitz_pullback {f : UnitAddCircle → ℝ} (hf : LipschitzWith 1 f) :
    LipschitzWith 1 (fun t : ℝ => f (t : UnitAddCircle)) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simpa [Real.dist_eq] using (hf.dist_le_mul (u : UnitAddCircle) (v : UnitAddCircle)).trans
    (mul_le_mul_of_nonneg_left (dist_coe_le u v) (by simp))

theorem lipschitz_periodic_lift {f : ℝ → ℝ} (hp : Function.Periodic f 1)
    (hf : LipschitzWith 1 f) : LipschitzWith 1 (fun x : UnitAddCircle => hp.lift x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let u := representative x
  have hu : (u : UnitAddCircle) = x := coe_representative x
  obtain ⟨v, hv, hd⟩ := exists_closest_lift u y
  rw [← hu, ← hv, hp.lift_coe, hp.lift_coe, hv, ← hd, ← Real.dist_eq]
  exact hf.dist_le_mul u v

/-- The prediction on the real line need not itself be periodic or Lipschitz. -/
abbrev PeriodicErasureRecovery (S : Finset UnitAddCircle) :=
  (e : ↥(S : Set UnitAddCircle)) → (↥(S.erase e : Set UnitAddCircle) → ℝ) → ℝ → ℝ

noncomputable def periodicSamples (S : Finset UnitAddCircle) (f : ℝ → ℝ) :
    ↥(S : Set UnitAddCircle) → ℝ := fun y => f (representative y)

def PeriodicErasureBoundOn (S : Finset UnitAddCircle) (A : PeriodicErasureRecovery S)
    (T : Set ℝ) (r : ℝ) : Prop :=
  ∀ (e : ↥(S : Set UnitAddCircle)) (t : ℝ), t ∈ T → ∀ f : ℝ → ℝ,
    Function.Periodic f 1 → LipschitzWith 1 f → |A e (periodicSamples (S.erase e) f) t - f t| ≤ r

private theorem samples_pullback (S : Finset UnitAddCircle) (f : UnitAddCircle → ℝ) :
    periodicSamples S (fun t => f (t : UnitAddCircle)) = samples S f := by
  funext y
  simp [periodicSamples, samples, coe_representative]

private theorem samples_lift (S : Finset UnitAddCircle) {f : ℝ → ℝ}
    (hp : Function.Periodic f 1) : samples S (fun x => hp.lift x) = periodicSamples S f := by
  funext y
  change hp.lift y = f (representative y)
  conv_lhs => rw [← coe_representative (y : UnitAddCircle), hp.lift_coe]

/-- Passing between the real-line formulation and the metric-circle formulation preserves
all attainable error bounds, on any specified set of query points. -/
theorem periodic_bound_iff (S : Finset UnitAddCircle) (T : Set ℝ) (r : ℝ) :
    (∃ A : PeriodicErasureRecovery S, PeriodicErasureBoundOn S A T r) ↔
      ∃ A : ErasureRecovery S, ∀ (e : ↥(S : Set UnitAddCircle)) (x : UnitAddCircle),
        x ∈ (fun t : ℝ => (t : UnitAddCircle)) '' T → PointwiseBound (S.erase e) (A e) x r := by
  constructor
  · rintro ⟨A, hA⟩
    let rep (x : UnitAddCircle) : ℝ :=
      if h : x ∈ (fun t : ℝ => (t : UnitAddCircle)) '' T then h.choose else 0
    refine ⟨fun e data x => A e data (rep x), ?_⟩
    intro e x hx f hf
    have hrep : rep x ∈ T ∧ (rep x : UnitAddCircle) = x := by
      simpa only [rep, dite_eq_left hx] using hx.choose_spec
    have h := hA e (rep x) hrep.1 _ (periodic_pullback f) (lipschitz_pullback hf)
    rw [samples_pullback, hrep.2] at h
    exact h
  · rintro ⟨A, hA⟩
    refine ⟨fun e data t => A e data (t : UnitAddCircle), ?_⟩
    intro e t ht f hp hf
    have h := hA e (t : UnitAddCircle) (mem_image_of_mem _ ht) _ (lipschitz_periodic_lift hp hf)
    change |A e (samples (S.erase e) (fun x => hp.lift x)) (t : UnitAddCircle) -
      hp.lift (t : UnitAddCircle)| ≤ r at h
    rw [samples_lift, hp.lift_coe] at h
    exact h

/-- Exact pointwise minimax for real periodic inputs, at a fixed real query point. -/
theorem periodic_adversarial_pointwise_minimax (S : Finset UnitAddCircle) (hS : 1 < S.card)
    (t : ℝ) :
    ∃ R, IsGreatest (range fun e : ↥(S : Set UnitAddCircle) =>
        infDist (t : UnitAddCircle) (S.erase e : Set UnitAddCircle)) R ∧
      IsLeast {r | ∃ A : PeriodicErasureRecovery S, PeriodicErasureBoundOn S A {t} r} R := by
  have hset : {r | ∃ A : PeriodicErasureRecovery S, PeriodicErasureBoundOn S A {t} r} =
      {r | ∃ A : ErasureRecovery S, ∀ e : ↥(S : Set UnitAddCircle),
        PointwiseBound (S.erase e) (A e) (t : UnitAddCircle) r} := by
    ext r
    simpa only [mem_ofPred_eq, image_singleton, mem_singleton_iff, forall_eq] using
      periodic_bound_iff S {t} r
  rw [hset]
  exact adversarial_pointwise_minimax S hS t

/-- Exact uniform minimax on the real line for 1-periodic 1-Lipschitz inputs. -/
theorem periodic_adversarial_uniform_minimax (S : Finset UnitAddCircle) (hS : 1 < S.card) {D : ℝ}
    (hD : IsGreatest (TwoGapLengths S) D) :
    IsLeast {r | ∃ A : PeriodicErasureRecovery S, PeriodicErasureBoundOn S A univ r} (D / 2) := by
  have hsurj : Function.Surjective (fun t : ℝ => (t : UnitAddCircle)) :=
    fun y => ⟨representative y, coe_representative y⟩
  have hset : {r | ∃ A : PeriodicErasureRecovery S, PeriodicErasureBoundOn S A univ r} =
      {r | ∃ A : ErasureRecovery S, ErasureBound S A r} := by
    ext r
    simpa only [mem_ofPred_eq, image_univ, hsurj.range_eq, mem_univ, true_implies,
      ErasureBound, UniformBound] using periodic_bound_iff S univ r
  rw [hset]
  exact adversarial_uniform_minimax S hS hD

end Circle

end ErasedKnot
