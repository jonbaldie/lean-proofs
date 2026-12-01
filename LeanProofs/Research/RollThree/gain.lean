import LeanProofs.Research.RollSpectrum.Damping
import LeanProofs.Research.RollSpectrum.Floquet
import LeanProofs.Research.RollSpectrum.WeakThreshold

/-! Spectral consequences of the RollThree trace law, independent of its realization. -/
namespace RollThree.Gain

open Lean.Grind Std RollSpectrum RollSpectrum.Cells
open Lean.Grind.Semiring Lean.Grind.CommSemiring Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered

variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- The scalar trace of a candidate period matrix. -/
def periodTrace (s x : K) : K := (s * (x + x⁻¹) / 2)^2 - 1

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
/-- Rewrite a physical trace supplied in the existing RollSpectrum normalization. -/
theorem periodTrace_eq_magnitude (s q r : K) (n : Nat) :
    periodTrace s (q^(2*n)/r) = (WeakThreshold.traceMagnitude q r s n)^2 - 1 := by
  unfold periodTrace WeakThreshold.traceMagnitude
  simp only [Field.div_eq_mul_inv, Field.inv_mul, Field.inv_inv]
  grind

private theorem inv_lt_one_of_gt_one {x : K} (hx : 1 < x) : x⁻¹ < 1 := by
  have hx0 : 0 < x := by grind
  have h := mul_lt_mul_of_pos_right hx (inv_pos_iff.mpr hx0)
  rwa [one_mul, Field.mul_inv_cancel (Preorder.ne_of_gt hx0)] at h

/-- Compare reciprocal traces on the expanding branch, allowing the endpoint 1. -/
theorem compare_reciprocal {u v : K} (hu : 1 ≤ u) (hv : 1 < v) :
    u + u⁻¹ < v + v⁻¹ ↔ u < v := by
  have hu0 : 0 < u := by grind
  have hv0 : 0 < v := by grind
  have hprod := mul_lt_mul_of_pos_left hv hu0
  have hf : 0 < u*v - 1 := by grind
  have h₁ := Field.mul_inv_cancel (Preorder.ne_of_gt hu0)
  have h₂ := Field.mul_inv_cancel (Preorder.ne_of_gt hv0)
  have he : (v + v⁻¹ - (u + u⁻¹)) * (u*v) = (v-u)*(u*v-1) := by grind
  have hleft := mul_lt_mul_iff_of_pos_right (a := 0) (b := v + v⁻¹ - (u + u⁻¹)) (mul_pos hu0 hv0)
  have hright := mul_lt_mul_iff_of_pos_right (a := 0) (b := v-u) hf
  rw [zero_mul, he] at hleft
  rw [zero_mul] at hright
  grind

/-- An additive form of the trace that exhibits its leading coefficient. -/
theorem periodTrace_expand {s x : K} (hs : s*s = 3) (hx : x ≠ 0) :
    periodTrace s x = 3/4 * x^2 + 1/2 + 3/4 * (x⁻¹)^2 := by
  have hi := Field.mul_inv_cancel hx
  unfold periodTrace
  grind

theorem periodTrace_bounds {s x : K} (hs : s*s = 3) (hx : 1 < x) :
    2 < x + x⁻¹ ∧ x + x⁻¹ < periodTrace s x ∧ periodTrace s x < x^2 + (x^2)⁻¹ := by
  have hx0 : 0 < x := by grind
  have hi := Field.mul_inv_cancel (Preorder.ne_of_gt hx0)
  have h := mul_pos (show 0 < x-1 by grind) (show 0 < 1-x⁻¹ from by
    have := inv_lt_one_of_gt_one hx; grind)
  let y := x + x⁻¹
  have hy : 2 < y := by dsimp [y]; grind
  have hL := mul_pos (show 0 < 3*y+2 by grind) (show 0 < y-2 by grind)
  have hU := mul_pos (show 0 < y+2 by grind) (show 0 < y-2 by grind)
  have ht : 4 * periodTrace s x = 3*y^2 - 4 := by unfold periodTrace y; grind
  have hu : x^2 + (x^2)⁻¹ = y^2 - 2 := by rw [Field.inv_pow]; dsimp [y]; grind
  change 2 < y ∧ y < periodTrace s x ∧ _
  grind

/-- The reusable interface. The same nonzero state realizes every power of the gain. -/
structure ExpandingMode (M : Mat K) (G : K) : Prop where
  expanding : 1 < G
  root : G + G⁻¹ = M.trace
  mode : ∃ v : K × K, v ≠ (0,0) ∧ M.act v = Mat.scale G v

omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem ExpandingMode.cycles {M : Mat K} {G : K} (h : ExpandingMode M G) :
    ∃ v : K × K, v ≠ (0,0) ∧ ∀ j : Nat, (M.pow j).act v = Mat.scale (G^j) v := by
  obtain ⟨v, hv, he⟩ := h.mode
  exact ⟨v, hv, Mat.act_pow_of_eigen he⟩

/-- A trace/determinant certificate suffices for every matrix, including at the first stride. -/
theorem no_threshold (roots : WeakThreshold.HasSquareRoots K) {M : Mat K} {s x : K}
    (hd : M.det = 1) (ht : M.trace = periodTrace s x) (hs : s*s = 3) (hx : 1 < x) :
    ∃ G : K, ExpandingMode M G ∧ x < G ∧ G < x^2 := by
  obtain ⟨hy, hL, hU⟩ := periodTrace_bounds hs hx
  obtain ⟨G, hG, he⟩ := WeakThreshold.exists_expanding_root roots (Std.lt_trans hy hL)
  have hi := Field.mul_inv_cancel (show G ≠ 0 by grind)
  have hchar : G^2 - M.trace*G + M.det = 0 := by rw [hd, ht, ← he]; grind
  have hsq := scalar_one_lt_pow hx (n := 2) (by decide)
  exact ⟨G, ⟨hG, he.trans ht.symm, Damping.has_mode hchar⟩,
    (compare_reciprocal (Preorder.le_of_lt hx) hG).mp (he ▸ hL),
    (compare_reciprocal (Preorder.le_of_lt hG) hsq).mp (he.symm ▸ hU)⟩

omit [LawfulOrderLT K] in
private theorem pow_pos' {a : K} (ha : 0 < a) (n : Nat) : 0 < a^n := by
  induction n with
  | zero => rw [pow_zero]; exact zero_lt_one
  | succ n ih => rw [pow_succ]; exact mul_pos ih ha

theorem stride_gt_one {q r : K} (hq : 1 ≤ q) (hr : 0 < r) (hr1 : r < 1) (n : Nat) :
    1 < q^(2*n)/r := by
  have h := scalar_pow_le_pow (show (0 : K) ≤ 1 by grind) hq (2*n)
  rw [one_pow] at h
  rw [Field.div_eq_mul_inv]
  exact (lt_mul_inv_iff_mul_lt _ _ hr).mpr (by grind)

/-- With the physical parameter inequalities the quantifier over strides includes zero. -/
theorem stride_mode (roots : WeakThreshold.HasSquareRoots K) {M : Mat K} {q r s : K} (n : Nat)
    (hq : 1 ≤ q) (hr : 0 < r) (hr1 : r < 1) (hs : s*s = 3)
    (hd : M.det = 1) (ht : M.trace = periodTrace s (q^(2*n)/r)) :
    ∃ G : K, ExpandingMode M G ∧ q^(2*n)/r < G ∧ G < (q^(2*n)/r)^2 :=
  no_threshold roots hd ht hs (stride_gt_one hq hr hr1 n)

/-- The expanding branch is unique. -/
theorem ExpandingMode.unique {M : Mat K} {G F : K} (hG : ExpandingMode M G)
    (hF : ExpandingMode M F) : G = F := by
  have h₁ := compare_reciprocal (Preorder.le_of_lt hG.expanding) hF.expanding
  have h₂ := compare_reciprocal (Preorder.le_of_lt hF.expanding) hG.expanding
  rw [hG.root, hF.root] at h₁ h₂
  grind

/-- Exact finite-period scalar damping test, also at a=1 or L=0. -/
theorem ExpandingMode.damping_iff {M : Mat K} {G a : K} (h : ExpandingMode M G)
    (ha : 0 < a) (ha1 : a ≤ 1) (L : Nat) :
    1 < a^L * G ↔ (a^L)⁻¹ + a^L < M.trace := by
  have hp := pow_pos' ha L
  have hi := Field.mul_inv_cancel (Preorder.ne_of_gt hp)
  have hb := scalar_pow_le_pow (Preorder.le_of_lt ha) ha1 L
  rw [one_pow] at hb
  have hd := mul_le_mul_of_nonneg_right hb (Preorder.le_of_lt (inv_pos_iff.mpr hp))
  have hc := compare_reciprocal (u := (a^L)⁻¹) (by grind) h.expanding
  rw [Field.inv_inv, h.root] at hc
  have hm := mul_lt_mul_iff_of_pos_left (a := (a^L)⁻¹) (b := G) hp
  rwa [hi, ← hc] at hm

omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem ExpandingMode.damped_cycles {M : Mat K} {G : K} (h : ExpandingMode M G)
    (g a : K) (L : Nat) :
    ∃ v : K × K, v ≠ (0,0) ∧ ∀ j : Nat,
      ((Damping.damp g (a^L) M).pow j).act v = Mat.scale ((a^L*G)^j) v := by
  obtain ⟨v, hv, he⟩ := h.mode
  exact ⟨_, Damping.shear_preserves_nonzero g hv,
    Mat.act_pow_of_eigen (Damping.eigen_damped g (a^L) G he)⟩

/-- Sharp affine envelopes in the variable x². Their offsets are approached at
    x=1 and at infinity, respectively. -/
theorem affine_bounds {M : Mat K} {G s x : K} (h : ExpandingMode M G)
    (ht : M.trace = periodTrace s x) (hs : s*s = 3) (hx : 1 < x) :
    3/4 * x^2 + 1/4 < G ∧ G < 3/4 * x^2 + 1/2 := by
  let z := x^2
  have hz : 1 < z := scalar_one_lt_pow hx (by decide)
  have hz0 : 0 < z := by grind
  have hzi := Field.mul_inv_cancel (Preorder.ne_of_gt hz0)
  have he := periodTrace_expand hs (show x ≠ 0 by grind)
  rw [← Field.inv_pow] at he
  change periodTrace s x = 3/4*z + 1/2 + 3/4*z⁻¹ at he
  have hr := h.root.trans (ht.trans he)
  let b := 3/4*z + 1/4
  have hb : 1 < b := by dsimp [b]; grind
  have hb0 : 0 < b := by grind
  have hbi := Field.mul_inv_cancel (Preorder.ne_of_gt hb0)
  have hgap : ((G+G⁻¹) - (b+b⁻¹))*(b*z) = 3/16*(z-1)^2 := by
    rw [hr]
    calc
      _ = ((3/4*z+1/2+3/4*z⁻¹-b)*b-1)*z := by grind
      _ = _ := by dsimp [b]; grind
  have hpos := mul_pos (show (0 : K) < 3/16 by grind) (sq_pos (show z-1 ≠ 0 by grind))
  have hsign := mul_lt_mul_iff_of_pos_right (a := 0) (b := G+G⁻¹-(b+b⁻¹)) (mul_pos hb0 hz0)
  rw [zero_mul, hgap] at hsign
  have hlo := (compare_reciprocal (Preorder.le_of_lt hb) h.expanding).mp
    (show b+b⁻¹ < G+G⁻¹ from by grind)
  obtain ⟨_, _, hu⟩ := periodTrace_bounds hs hx
  have hGz := (compare_reciprocal (Preorder.le_of_lt h.expanding) hz).mp
    (h.root.symm ▸ ht.symm ▸ hu)
  have hinv : z⁻¹ < G⁻¹ := by
    have hh := mul_lt_mul_of_pos_right hGz (inv_pos_iff.mpr hz0)
    rw [hzi, mul_comm G] at hh
    have hG0 : 0 < G := Std.lt_trans zero_lt_one h.expanding
    simpa only [one_mul] using (lt_mul_inv_iff_mul_lt _ 1 hG0).mpr hh
  have hiz := inv_pos_iff.mpr hz0
  exact ⟨hlo, by change G < 3/4*z+1/2; grind⟩

def periodLength (k n : Nat) : Nat := 96*k + 96*n + 24

/-- Includes the attenuation of the fixed guard. -/
def coefficient (a r : K) (k : Nat) : K := 3/4 * a^(96*k+24) / r^2

/-- Two-sided estimate for the attenuated gain, with explicit error at every stride. -/
theorem scaled_bounds {M : Mat K} {G q r s a : K} (k n : Nat)
    (h : ExpandingMode M G) (ht : M.trace = periodTrace s (q^(2*n)/r))
    (hs : s*s = 3) (hx : 1 < q^(2*n)/r) (ha : 0 < a) :
    coefficient a r k * (q*a^24)^(4*n) < a^(periodLength k n)*G ∧
    a^(periodLength k n)*G < coefficient a r k * (q*a^24)^(4*n) +
      a^(96*k+24)/2 * (a^24)^(4*n) := by
  have hA := pow_pos' ha (periodLength k n)
  obtain ⟨hl, hu⟩ := affine_bounds h ht hs hx
  have hlow := mul_lt_mul_of_pos_left hl hA
  have hupp := mul_lt_mul_of_pos_left hu hA
  have hlen : a^(periodLength k n) = a^(96*k+24) * (a^24)^(4*n) := by
    rw [← scalar_pow_mul, ← pow_add]
    congr 1
    unfold periodLength
    omega
  have hqpow : (q^(2*n))^2 = q^(4*n) := by rw [← scalar_pow_mul]; congr 1 <;> omega
  have hid : a^(periodLength k n) * (3/4 * (q^(2*n)/r)^2) =
      coefficient a r k * (q*a^24)^(4*n) := by
    rw [hlen, Field.div_eq_mul_inv (q^(2*n)) r, mul_pow (q^(2*n)), hqpow, ← Field.inv_pow,
      coefficient, Field.div_eq_mul_inv _ (r^2), mul_pow q]
    grind
  constructor
  · have hgap := mul_pos hA (show (0 : K) < 1/4 by grind)
    grind
  · rw [← hid]
    calc
      _ < _ := hupp
      _ = _ := by rw [hlen]; grind

attribute [local instance] Semiring.natCast

private theorem eventually_small {t : K} (arch : WeakThreshold.Archimedean K) (ht : 0 < t)
    (ht1 : t < 1) (B E : K) (hE : 0 < E) :
    WeakThreshold.Eventually (fun n => B*t^(4*n) < E) := by
  have hit := Field.mul_inv_cancel (Preorder.ne_of_gt ht)
  have higt := mul_lt_mul_of_pos_right ht1 (inv_pos_iff.mpr ht)
  obtain ⟨N, hN⟩ := WeakThreshold.eventually_power_gt arch (show 1 < t⁻¹ by grind) 4
    (by decide) (B/E)
  refine ⟨N, fun n hn => ?_⟩
  have hh := hN n hn
  change B/E < (t⁻¹)^(4*n) at hh
  rw [Field.div_eq_mul_inv, ← Field.inv_pow] at hh
  have hB := (mul_inv_lt_iff_lt_mul _ _ hE).mp hh
  have hp := pow_pos' ht (4*n)
  have hmul := mul_lt_mul_of_pos_right hB hp
  have hi := Field.mul_inv_cancel (Preorder.ne_of_gt hp)
  grind

/-- Exact eventual classification for a fixed guard, including the doubly critical
    case. The same stride threshold works for all matrices with the stated trace. -/
theorem fixed_guard_threshold (arch : WeakThreshold.Archimedean K) (k : Nat)
    {q r s a : K} (hq : 1 < q) (hr : 0 < r) (hr1 : r < 1) (hs : s*s = 3)
    (ha : 0 < a) :
    WeakThreshold.Eventually (fun n => ∀ {M : Mat K} {G : K}, ExpandingMode M G →
      M.trace = periodTrace s (q^(2*n)/r) →
      (1 < a^(periodLength k n)*G ↔
        1 < q*a^24 ∨ (q*a^24 = 1 ∧ 1 ≤ coefficient a r k))) := by
  let p := q*a^24
  let C := coefficient a r k
  let B := a^(96*k+24)/2
  have ht := pow_pos' ha 24
  have hC : 0 < C := by
    change 0 < 3/4 * a^(96*k+24) / r^2
    rw [Field.div_eq_mul_inv]
    exact mul_pos (mul_pos (by grind) (pow_pos' ha _)) (inv_pos_iff.mpr (pow_pos' hr 2))
  have htlt : a^24 < p := by simpa only [one_mul] using mul_lt_mul_of_pos_right hq ht
  have bounds (n : Nat) {M : Mat K} {G : K} (h : ExpandingMode M G)
      (he : M.trace = periodTrace s (q^(2*n)/r)) :=
    scaled_bounds k n h he hs (stride_gt_one (Preorder.le_of_lt hq) hr hr1 n) ha
  by_cases hp : 1 < p
  · obtain ⟨N, hN⟩ := WeakThreshold.eventually_power_gt arch hp 4 (by decide) C⁻¹
    refine ⟨N, fun n hn M G h he => ?_⟩
    have hbig := mul_lt_mul_of_pos_left (hN n hn) hC
    rw [Field.mul_inv_cancel (Preorder.ne_of_gt hC)] at hbig
    exact iff_of_true (Std.lt_trans hbig (bounds n h he).1) (Or.inl hp)
  · by_cases hpc : p = 1
    · by_cases hcrit : 1 ≤ C
      · refine ⟨0, fun n _ M G h he => ?_⟩
        have hl : C*p^(4*n) < _ := (bounds n h he).1
        rw [hpc, one_pow, mul_one] at hl
        exact iff_of_true (Std.lt_of_le_of_lt hcrit hl) (Or.inr ⟨hpc, hcrit⟩)
      · obtain ⟨N, hN⟩ := eventually_small arch ht (show a^24 < 1 by grind) B (1-C) (by grind)
        refine ⟨N, fun n hn M G h he => ?_⟩
        have hu : _ < C*p^(4*n) + B*(a^24)^(4*n) := (bounds n h he).2
        rw [hpc, one_pow, mul_one] at hu
        have hsmall := hN n hn
        change B*(a^24)^(4*n) < 1-C at hsmall
        exact iff_of_false (by grind) (by change ¬(1 < p ∨ (p = 1 ∧ 1 ≤ C)); grind)
    · have hplt : p < 1 := by grind
      obtain ⟨N, hN⟩ := eventually_small arch (show 0 < p by grind) hplt C (1/2) (by grind)
      obtain ⟨J, hJ⟩ := eventually_small arch ht (Std.lt_trans htlt hplt) B (1/2) (by grind)
      refine ⟨max N J, fun n hn M G h he => ?_⟩
      have hu : _ < C*p^(4*n) + B*(a^24)^(4*n) := (bounds n h he).2
      have h₁ : C*p^(4*n) < 1/2 := hN n (by omega)
      have h₂ : B*(a^24)^(4*n) < 1/2 := hJ n (by omega)
      exact iff_of_false (by grind) (by change ¬(1 < p ∨ (p = 1 ∧ 1 ≤ C)); grind)

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
/-- The coefficient on the critical surface is 3 divided by 4 r² q^(4k+1). -/
theorem coefficient_critical {a q r : K} (k : Nat) (hp : q*a^24 = 1) :
    coefficient a r k = 3/(4*r^2*q^(4*k+1)) := by
  have ha : a^24 = q⁻¹ := Field.eq_inv_of_mul_eq_one (by rw [mul_comm]; exact hp)
  unfold coefficient
  rw [show 96*k+24 = 24*(4*k+1) by omega, scalar_pow_mul, ha, ← Field.inv_pow]
  simp only [Field.div_eq_mul_inv, Field.inv_mul]
  grind

/-- Parameter-only condition giving the strict cutoff of the maritime ratios.
    The witness for the parameter inequality can be supplied by
    RollSpectrum.WeakThreshold.maritime_parameter_bounds. -/
theorem strict_cutoff (arch : WeakThreshold.Archimedean K) (k : Nat) {q r s a : K}
    (hq : 1 < q) (hr : 0 < r) (hr1 : r < 1) (hs : s*s = 3) (ha : 0 < a)
    (hmargin : 3 < 4*r^2*q) :
    WeakThreshold.Eventually (fun n => ∀ {M : Mat K} {G : K}, ExpandingMode M G →
      M.trace = periodTrace s (q^(2*n)/r) →
      (1 < a^(periodLength k n)*G ↔ 1 < q*a^24)) := by
  obtain ⟨N, hN⟩ := fixed_guard_threshold arch k hq hr hr1 hs ha
  refine ⟨N, fun n hn M G h he => (hN n hn h he).trans ?_⟩
  constructor
  · rintro (hp | ⟨hp, hc⟩)
    · exact hp
    · have hpow := scalar_pow_mono_exponent (Preorder.le_of_lt hq) (m := 1) (n := 4*k+1) (by omega)
      rw [pow_one] at hpow
      have hfactor : 0 < 4*r^2 := mul_pos (by grind) (pow_pos' hr 2)
      have hden := Std.lt_of_lt_of_le hmargin
        (mul_le_mul_of_nonneg_left hpow (Preorder.le_of_lt hfactor))
      have hpos : 0 < 4*r^2*q^(4*k+1) := by grind
      rw [coefficient_critical k hp, Field.div_eq_mul_inv] at hc
      have hlt := (mul_inv_lt_iff_lt_mul 3 1 hpos).mpr (by simpa only [one_mul] using hden)
      grind
  · exact Or.inl

end RollThree.Gain
