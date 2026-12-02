import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Rat.Floor

/-!
Exact rational upper certificate for the marked-sibling scalar insertion bound.

The computation uses midpoint quartering, outward-rounded logarithm enclosures, and affine
bounds at the three vertices of each terminal triangle. The proof transports those bounds to
real barycentric combinations, including both indicator boundaries.
-/

namespace MarkedSibling

open Real Set Finset

private def series {R : Type*} [Field R] (z : R) : ℕ → R
  | 0 => 0
  | n + 1 => series z n + z ^ (2 * n + 1) / (↑(2 * n + 1) : R)

private theorem series_eq_sum (z : ℝ) (n : ℕ) :
    series z n = ∑ i ∈ range n, z ^ (2 * i + 1) / (2 * i + 1) := by
  induction n with
  | zero => simp [series]
  | succ n ih => simp [series, Finset.sum_range_succ, ih]

private theorem cast_series (z : ℚ) (n : ℕ) :
    (↑(series z n) : ℝ) = series (z : ℝ) n := by
  induction n with
  | zero => simp [series]
  | succ n ih => simp [series, ih]

private theorem sharp_log_tail {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) (n : ℕ) :
    1 / 2 * log ((1 + x) / (1 - x)) ≤
      series x n + x ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * (1 - x ^ 2)) := by
  -- Freeze the denominator at x so the derivative of the proposed tail dominates on [0,x].
  let d : ℝ := 1 - x ^ 2
  have hd : 0 < d := by dsimp [d]; nlinarith [mul_nonneg hx₀ (sub_nonneg.mpr hx₁.le)]
  let F (y : ℝ) := y ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * d) -
    (1 / 2 * log ((1 + y) / (1 - y)) -
      ∑ i ∈ range n, y ^ (2 * i + 1) / (2 * i + 1))
  let D (y : ℝ) := (y ^ 2) ^ n / d - (y ^ 2) ^ n / (1 - y ^ 2)
  have hderiv : ∀ y ∈ Icc 0 x, HasDerivAt F (D y) y := by
    intro y hy
    have hy₀ : -1 < y := by linarith [hy.1]
    have hy₁ : y < 1 := hy.2.trans_lt hx₁
    have he : HasDerivAt (fun t : ℝ => t ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * d))
        ((y ^ 2) ^ n / d) y := by
      refine ((hasDerivAt_pow (2 * n + 1) y).div_const _).congr_deriv ?_
      push_cast
      rw [pow_mul]
      have hne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    exact he.sub (hasDerivAt_half_log_one_add_div_one_sub_sub_sum_range n hy₀ hy₁)
  have hmono : MonotoneOn F (Icc 0 x) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
      (fun y hy => (hderiv y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hderiv y (interior_subset hy)).hasDerivWithinAt) ?_
    intro y hy
    have hy' : y ∈ Icc 0 x := interior_subset hy
    have hdy : d ≤ 1 - y ^ 2 := by
      dsimp [d]
      exact sub_le_sub_left (pow_le_pow_left₀ hy'.1 hy'.2 2) 1
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left (by positivity) hd hdy)
  have h := hmono ⟨le_rfl, hx₀⟩ ⟨hx₀, le_rfl⟩ hx₀
  have hF : F 0 = 0 := by simp [F]
  rw [hF] at h
  rw [series_eq_sum]
  dsimp only [F, d] at h
  linarith

private def mantissa (x : ℚ) : ℚ × ℚ :=
  let z := (x - 1) / (x + 1)
  let s := 2 * series z 14
  (s, s + 2 * z ^ 29 / (29 * (1 - z ^ 2)))

private theorem mantissa_sound {x : ℚ} (h₀ : 1 ≤ x) (h₁ : x ≤ 2) :
    (↑(mantissa x).1 : ℝ) ≤ log (x : ℝ) ∧ log (x : ℝ) ≤ (↑(mantissa x).2 : ℝ) := by
  have h₀' : 1 ≤ (x : ℝ) := by exact_mod_cast h₀
  have h₁' : (x : ℝ) ≤ 2 := by exact_mod_cast h₁
  let z : ℝ := ((x : ℝ) - 1) / ((x : ℝ) + 1)
  have hz₀ : 0 ≤ z := div_nonneg (by linarith) (by linarith)
  have hz₁ : z < 1 := (div_lt_one (by linarith : 0 < (x : ℝ) + 1)).2 (by linarith)
  have he : (1 + z) / (1 - z) = (x : ℝ) := by
    have hn : (x : ℝ) + 1 ≠ 0 := by linarith
    have hz : 1 - z ≠ 0 := by linarith
    apply (div_eq_iff hz).2
    dsimp [z]
    field_simp
    ring
  have lo := sum_range_le_log_div hz₀ hz₁ 14
  rw [← series_eq_sum, he] at lo
  have hi := sharp_log_tail hz₀ hz₁ 14
  rw [he] at hi
  simp only [mantissa, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_add, Rat.cast_div, Rat.cast_pow,
    Rat.cast_sub, Rat.cast_one, cast_series]
  constructor
  · linarith
  · norm_num at hi
    linarith [show 2 * (z ^ 29 / (29 * (1 - z ^ 2))) =
      2 * z ^ 29 / (29 * (1 - z ^ 2)) by ring]

private def scaleIndex : ℕ → ℚ → ℕ
  | 0, _ => 0
  | n + 1, x => if 1 ≤ x then 0 else scaleIndex n (2 * x) + 1

private theorem scaleIndex_spec {n : ℕ} {x : ℚ} (hx : 1 ≤ x * 2 ^ n) (hx' : x ≤ 2) :
    1 ≤ x * 2 ^ scaleIndex n x ∧ x * 2 ^ scaleIndex n x ≤ 2 := by
  induction n generalizing x with
  | zero => simpa [scaleIndex] using And.intro hx hx'
  | succ n ih =>
    by_cases h : 1 ≤ x
    · simpa [scaleIndex, h] using And.intro h hx'
    · have he : x * 2 ^ (n + 1) = 2 * x * 2 ^ n := by rw [pow_succ]; ring
      rw [he] at hx
      have he' : x * 2 ^ (scaleIndex n (2 * x) + 1) = 2 * x * 2 ^ scaleIndex n (2 * x) := by
        rw [pow_succ]; ring
      simpa [scaleIndex, h, he'] using ih hx (by linarith [lt_of_not_ge h])

private def roundDown (x : ℚ) : ℚ := (⌊x * 1000000000000⌋ : ℤ) / (1000000000000 : ℚ)

private theorem roundDown_le (x : ℚ) : roundDown x ≤ x := by
  apply (div_le_iff₀ (by norm_num : (0 : ℚ) < 1000000000000)).2
  exact Int.floor_le _

private def scaledLogBounds (x : ℚ) : ℚ × ℚ :=
  let k := scaleIndex 16 x
  let y := x * 2 ^ k
  let m := mantissa y
  let two := mantissa 2
  (roundDown (m.1 - k * two.2), -roundDown (-(m.2 - k * two.1)))

private def logBounds (x : ℚ) : ℚ × ℚ := if x = 0 then (0, 0) else scaledLogBounds x

private def ValidArg (x : ℚ) : Prop := x = 0 ∨ (1 / 65536 ≤ x ∧ x ≤ 2)

private instance (x : ℚ) : Decidable (ValidArg x) := inferInstanceAs (Decidable (_ ∨ _))

private theorem logBounds_sound {x : ℚ} (hx : ValidArg x) (hn : x ≠ 0) :
    (↑(logBounds x).1 : ℝ) ≤ log (x : ℝ) ∧ log (x : ℝ) ≤ (↑(logBounds x).2 : ℝ) := by
  obtain ⟨hx₀, hx₁⟩ := hx.resolve_left hn
  let k := scaleIndex 16 x
  let y := x * 2 ^ k
  have hs : 1 ≤ x * 2 ^ 16 := by linarith only [hx₀]
  have hy : 1 ≤ y ∧ y ≤ 2 := scaleIndex_spec hs hx₁
  have hm := mantissa_sound hy.1 hy.2
  have ht := mantissa_sound (x := 2) (by norm_num) (by norm_num)
  norm_cast at ht
  have hn' : (x : ℝ) ≠ 0 := by exact_mod_cast hn
  have he : log (y : ℝ) = log (x : ℝ) + (k : ℝ) * log 2 := by
    simp only [y, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat]
    rw [log_mul hn' (by positivity), log_pow]
  simp only [logBounds, ite_eq_right hn]
  change (↑(roundDown ((mantissa y).1 - k * (mantissa 2).2)) : ℝ) ≤ _ ∧ _ ≤
    (↑(-roundDown (-((mantissa y).2 - k * (mantissa 2).1))) : ℝ)
  constructor
  · refine (Rat.cast_le.mpr (roundDown_le _)).trans ?_
    push_cast
    linarith [hm.1, mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg k)]
  · refine le_trans ?_ (Rat.cast_le.mpr (neg_le_neg (roundDown_le _)))
    push_cast
    linarith [hm.2, mul_le_mul_of_nonneg_left ht.1 (Nat.cast_nonneg k)]

private theorem validArg_nonneg {x : ℚ} (h : ValidArg x) : 0 ≤ (x : ℝ) := by
  have h' : 0 ≤ x := by
    rcases h with rfl | ⟨h, _⟩
    · rfl
    · linarith
  exact_mod_cast h'

private def lowerF (x : ℚ) (hi : ℚ := (logBounds x).2) : ℚ := if x = 0 then 0 else -x * hi

private theorem lowerF_sound {x : ℚ} (h : ValidArg x) :
    (↑(lowerF x) : ℝ) ≤ negMulLog (x : ℝ) := by
  by_cases hx : x = 0
  · simp [hx, lowerF]
  simp only [lowerF, ite_eq_right hx, Rat.cast_mul, Rat.cast_neg, negMulLog]
  exact mul_le_mul_of_nonpos_left (logBounds_sound h hx).2 (neg_nonpos.mpr (validArg_nonneg h))

private structure Line where
  intercept : ℚ
  slope : ℚ

private def Line.eval {R : Type*} [Field R] [CharZero R] (l : Line) (x : R) : R :=
  (l.intercept : R) + (l.slope : R) * x

private theorem tangent_log {m x : ℝ} (hm : 0 < m) (hx : 0 ≤ x) :
    negMulLog x ≤ m + (-1 - log m) * x := by
  rcases eq_or_lt_of_le hx with rfl | hx'
  · simpa using hm.le
  have h := log_le_sub_one_of_pos (div_pos hm hx')
  rw [log_div hm.ne' hx'.ne'] at h
  have h' := mul_le_mul_of_nonneg_right h hx
  have he : m / x * x = m := div_mul_cancel₀ _ hx'.ne'
  simp only [negMulLog, sub_mul, he] at h' ⊢
  linarith

private def tangent (m : ℚ) (lo : ℚ := (logBounds m).1) : Line :=
  if m = 0 then ⟨0, 0⟩ else ⟨m, -1 - lo⟩

private theorem tangent_sound {m : ℚ} {x : ℝ} (hm : ValidArg m) (hx : 0 ≤ x)
    (hzero : m = 0 → x = 0) : negMulLog x ≤ (tangent m).eval x := by
  by_cases h : m = 0
  · simp [h, hzero h, tangent, Line.eval]
  have h' : (m : ℝ) ≠ 0 := by exact_mod_cast h
  have hm' : 0 < (m : ℝ) := (validArg_nonneg hm).lt_of_ne h'.symm
  have hl := (logBounds_sound hm h).1
  simp only [tangent, ite_eq_right h, Line.eval, Rat.cast_sub, Rat.cast_neg, Rat.cast_one]
  have hs : -1 - log (m : ℝ) ≤ -1 - (↑(logBounds m).1 : ℝ) := by linarith
  have hp := mul_le_mul_of_nonneg_right hs hx
  linarith [tangent_log hm' hx]

private def chord (l h : ℚ) (lLog : ℚ := (logBounds l).2) (hLog : ℚ := (logBounds h).2) : Line :=
  let u := lowerF l lLog
  let w := lowerF h hLog
  if l = h then ⟨u, 0⟩ else
    let s := (w - u) / (h - l)
    ⟨u - s * l, s⟩

private theorem chord_sound {l h : ℚ} {x : ℝ} (hl : ValidArg l) (hh : ValidArg h)
    (hle : (l : ℝ) ≤ x) (hge : x ≤ (h : ℝ)) : (chord l h).eval x ≤ negMulLog x := by
  by_cases he : l = h
  · have hx : x = (l : ℝ) := le_antisymm (he ▸ hge) hle
    simpa [chord, he, hx, Line.eval] using lowerF_sound hl
  have hd' : (l : ℝ) ≠ (h : ℝ) := by exact_mod_cast he
  have hd : 0 < (h : ℝ) - (l : ℝ) := sub_pos.mpr ((hle.trans hge).lt_of_ne hd')
  let u := ((h : ℝ) - x) / ((h : ℝ) - (l : ℝ))
  let v := (x - (l : ℝ)) / ((h : ℝ) - (l : ℝ))
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hge) hd.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hle) hd.le
  have huv : u + v = 1 := by dsimp [u, v]; field_simp; ring
  have hx : u * (l : ℝ) + v * (h : ℝ) = x := by dsimp [u, v]; field_simp; ring
  have hconc := concaveOn_negMulLog.2 (x := (l : ℝ)) (y := (h : ℝ))
    (validArg_nonneg hl) (validArg_nonneg hh) hu hv huv
  simp only [smul_eq_mul, hx] at hconc
  refine le_trans ?_ (le_trans (add_le_add (mul_le_mul_of_nonneg_left (lowerF_sound hl) hu)
    (mul_le_mul_of_nonneg_left (lowerF_sound hh) hv)) hconc)
  simp only [chord, Line.eval, ite_eq_right he, Rat.cast_sub, Rat.cast_div, Rat.cast_mul]
  dsimp [u, v]
  field_simp
  ring_nf
  apply le_refl

/-- The entropy coefficient used in the marked-sibling potential. -/
def entropyWeight : ℚ := 5411 / 20000

/-- The sibling mass coefficient used in the marked-sibling potential. -/
def massWeight : ℚ := 1 / 2000

/-- The scalar insertion bound, before scaling by the pre-insertion maximum pair length. -/
def limit : ℚ := 34589 / 49878

/-- The real scalar objective from the marked-sibling increment estimate. -/
noncomputable def objective (a b : ℝ) : ℝ :=
  negMulLog (1 - a) + negMulLog (1 - b) + (1 + (entropyWeight : ℝ)) * negMulLog (a + b) -
    (entropyWeight : ℝ) * (negMulLog a + negMulLog b) +
    (if 19 * (a + b) ≤ 10 then (massWeight : ℝ) * (a + b) else 0) -
    (if 10 * a > 9 * b then (massWeight : ℝ) * a else 0)

private structure Triple (X : Type*) where
  p : X
  q : X
  r : X

private def Triple.map {X Y : Type*} (t : Triple X) (f : X → Y) : Triple Y :=
  ⟨f t.p, f t.q, f t.r⟩

private abbrev Triangle := Triple (ℚ × ℚ)

private def low (s : Triple ℚ) : ℚ := min s.p (min s.q s.r)
private def high (s : Triple ℚ) : ℚ := max s.p (max s.q s.r)
private def midpointArg (s : Triple ℚ) : ℚ := (low s + high s) / 2

private def blend (s : Triple ℚ) (u v w : ℝ) : ℝ := u * s.p + v * s.q + w * s.r

private theorem blend_bounds {s : Triple ℚ} {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : 0 ≤ w) (hs : u + v + w = 1) :
    (low s : ℝ) ≤ blend s u v w ∧ blend s u v w ≤ (high s : ℝ) := by
  have hlo : low s ≤ s.p ∧ low s ≤ s.q ∧ low s ≤ s.r := by
    exact ⟨min_le_left .., (min_le_right ..).trans (min_le_left ..),
      (min_le_right ..).trans (min_le_right ..)⟩
  have hhi : s.p ≤ high s ∧ s.q ≤ high s ∧ s.r ≤ high s := by
    exact ⟨le_max_left .., (le_max_left ..).trans (le_max_right ..),
      (le_max_right ..).trans (le_max_right ..)⟩
  have hl (x : ℚ) (hx : low s ≤ x) (c : ℝ) (hc : 0 ≤ c) :
      c * (low s : ℝ) ≤ c * (x : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hx) hc
  have hh (x : ℚ) (hx : x ≤ high s) (c : ℝ) (hc : 0 ≤ c) :
      c * (x : ℝ) ≤ c * (high s : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hx) hc
  have el : u * (low s : ℝ) + v * (low s : ℝ) + w * (low s : ℝ) = (low s : ℝ) := by
    linear_combination (low s : ℝ) * hs
  have eh : u * (high s : ℝ) + v * (high s : ℝ) + w * (high s : ℝ) = (high s : ℝ) := by
    linear_combination (high s : ℝ) * hs
  exact ⟨el ▸ add_le_add (add_le_add (hl _ hlo.1 _ hu) (hl _ hlo.2.1 _ hv)) (hl _ hlo.2.2 _ hw),
    eh ▸ add_le_add (add_le_add (hh _ hhi.1 _ hu) (hh _ hhi.2.1 _ hv)) (hh _ hhi.2.2 _ hw)⟩

private def tangentOn (s : Triple ℚ) : Line := tangent (midpointArg s)
private def chordOn (s : Triple ℚ) : Line := chord (low s) (high s)

private theorem tangentOn_sound {s : Triple ℚ} {x : ℝ} (hm : ValidArg (midpointArg s))
    (hl : 0 ≤ low s) (hx : (low s : ℝ) ≤ x) (hy : x ≤ (high s : ℝ)) :
    negMulLog x ≤ (tangentOn s).eval x := by
  have hl' : 0 ≤ (low s : ℝ) := by exact_mod_cast hl
  refine tangent_sound hm (hl'.trans hx) ?_
  intro he
  have he' : (low s : ℝ) + (high s : ℝ) = 0 := by
    unfold midpointArg at he
    have hh : ((low s : ℝ) + (high s : ℝ)) / 2 = 0 := by exact_mod_cast he
    linarith
  linarith

private def colA (t : Triangle) := t.map Prod.fst
private def colB (t : Triangle) := t.map Prod.snd
private def colG (t : Triangle) := t.map fun p => p.1 + p.2
private def colU (t : Triangle) := t.map fun p => 1 - p.1
private def colV (t : Triangle) := t.map fun p => 1 - p.2
private def colD (t : Triangle) := t.map fun p => 10 * p.1 - 9 * p.2

private def gain (t : Triangle) : ℚ := if 19 * low (colG t) ≤ 10 then massWeight else 0
private def loss (t : Triangle) : ℚ := if 0 < low (colD t) then massWeight else 0

private def ValidCell (t : Triangle) : Prop :=
  (0 ≤ low (colU t) ∧ ValidArg (midpointArg (colU t))) ∧
  (0 ≤ low (colV t) ∧ ValidArg (midpointArg (colV t))) ∧
  (0 ≤ low (colG t) ∧ ValidArg (midpointArg (colG t))) ∧
  (ValidArg (low (colA t)) ∧ ValidArg (high (colA t))) ∧
  (ValidArg (low (colB t)) ∧ ValidArg (high (colB t)))

private instance (t : Triangle) : Decidable (ValidCell t) := by unfold ValidCell; infer_instance

private def assemble {R : Type*} [Field R] [CharZero R]
    (tu tv tg ca cb : Line) (g l : ℚ) (a b : R) : R :=
  tu.eval (1 - a) + tv.eval (1 - b) + (1 + (entropyWeight : R)) * tg.eval (a + b) -
    (entropyWeight : R) * (ca.eval a + cb.eval b) + (g : R) * (a + b) - (l : R) * a

private def cellValue {R : Type*} [Field R] [CharZero R] (t : Triangle) (a b : R) : R :=
  assemble (tangentOn (colU t)) (tangentOn (colV t)) (tangentOn (colG t))
    (chordOn (colA t)) (chordOn (colB t)) (gain t) (loss t) a b

private theorem cast_cellValue (t : Triangle) (a b : ℚ) :
    (↑(cellValue t a b) : ℝ) = cellValue t (a : ℝ) (b : ℝ) := by
  simp [cellValue, assemble, Line.eval]

private theorem cellValue_blend (t : Triangle) {u v w : ℝ} (hs : u + v + w = 1) :
    cellValue t (blend (colA t) u v w) (blend (colB t) u v w) =
      u * cellValue t (t.p.1 : ℝ) (t.p.2 : ℝ) + v * cellValue t (t.q.1 : ℝ) (t.q.2 : ℝ) +
      w * cellValue t (t.r.1 : ℝ) (t.r.2 : ℝ) := by
  let out := u * cellValue t (t.p.1 : ℝ) (t.p.2 : ℝ) + v * cellValue t (t.q.1 : ℝ) (t.q.2 : ℝ) +
    w * cellValue t (t.r.1 : ℝ) (t.r.2 : ℝ)
  change _ = out
  calc
    _ = out + (1 - (u + v + w)) * cellValue t (0 : ℝ) 0 := by
      simp only [out, cellValue, assemble, Line.eval, blend, colA, colB, Triple.map]
      ring
    _ = _ := by rw [hs, sub_self, zero_mul, add_zero]

private theorem cellValue_sound {t : Triangle} (ht : ValidCell t) {u v w : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : u + v + w = 1) :
    objective (blend (colA t) u v w) (blend (colB t) u v w) ≤
      cellValue t (blend (colA t) u v w) (blend (colB t) u v w) := by
  let a := blend (colA t) u v w
  let b := blend (colB t) u v w
  have hA := blend_bounds (s := colA t) hu hv hw hs
  have hB := blend_bounds (s := colB t) hu hv hw hs
  have hG : blend (colG t) u v w = a + b := by
    simp only [a, b, blend, colA, colB, colG, Triple.map, Rat.cast_add]; ring
  have hU : blend (colU t) u v w = 1 - a := by
    simp only [a, blend, colA, colU, Triple.map, Rat.cast_sub, Rat.cast_one]
    linear_combination hs
  have hV : blend (colV t) u v w = 1 - b := by
    simp only [b, blend, colB, colV, Triple.map, Rat.cast_sub, Rat.cast_one]
    linear_combination hs
  have hD : blend (colD t) u v w = 10 * a - 9 * b := by
    simp only [a, b, blend, colA, colB, colD, Triple.map, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat]
    ring
  have hGb := blend_bounds (s := colG t) hu hv hw hs
  have hUb := blend_bounds (s := colU t) hu hv hw hs
  have hVb := blend_bounds (s := colV t) hu hv hw hs
  rw [hG] at hGb
  rw [hU] at hUb
  rw [hV] at hVb
  obtain ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩, ⟨hg0, hg1⟩, ⟨ha0, ha1⟩, hb0, hb1⟩ := ht
  have h₁ := tangentOn_sound hu1 hu0 hUb.1 hUb.2
  have h₂ := tangentOn_sound hv1 hv0 hVb.1 hVb.2
  have h₃ := tangentOn_sound hg1 hg0 hGb.1 hGb.2
  have h₄ := chord_sound ha0 ha1 hA.1 hA.2
  have h₅ := chord_sound hb0 hb1 hB.1 hB.2
  have hT : 0 ≤ (entropyWeight : ℝ) := by norm_num [entropyWeight]
  have hE : 0 ≤ (massWeight : ℝ) := by norm_num [massWeight]
  have ha : 0 ≤ a := (validArg_nonneg ha0).trans hA.1
  have hg : 0 ≤ a + b := ha.trans (le_add_of_nonneg_right ((validArg_nonneg hb0).trans hB.1))
  have h₆ : (if 19 * (a + b) ≤ 10 then (massWeight : ℝ) * (a + b) else 0) ≤
      (gain t : ℝ) * (a + b) := by
    by_cases hp : 19 * low (colG t) ≤ 10
    · simp only [gain, ite_eq_left hp]
      split_ifs
      · rfl
      · positivity
    · have hnp : ¬19 * (low (colG t) : ℝ) ≤ 10 := by exact_mod_cast hp
      have hnp' : ¬19 * (a + b) ≤ 10 := by
        intro hh; exact hnp (by linarith [hGb.1])
      simp [gain, hp, hnp']
  have h₇ : (loss t : ℝ) * a ≤ (if 10 * a > 9 * b then (massWeight : ℝ) * a else 0) := by
    by_cases hp : 0 < low (colD t)
    · have hp' : 0 < (low (colD t) : ℝ) := by exact_mod_cast hp
      have hDb := (blend_bounds (s := colD t) hu hv hw hs).1
      rw [hD] at hDb
      have hh : 10 * a > 9 * b := by linarith
      simp [loss, hp, hh]
    · simp only [loss, ite_eq_right hp, Rat.cast_zero, zero_mul]
      split_ifs
      · positivity
      · rfl
  change objective a b ≤ cellValue t a b
  unfold objective cellValue assemble chordOn
  linarith [mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 1 + (entropyWeight : ℝ)),
    mul_le_mul_of_nonneg_left (add_le_add h₄ h₅) hT]

private def Inside (t : Triangle) (a b : ℝ) : Prop :=
  ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧
    a = blend (colA t) u v w ∧ b = blend (colB t) u v w

private def bound (t : Triangle) : ℚ :=
  high (t.map fun p => cellValue t p.1 p.2)

private structure Inputs where
  u : ℚ
  v : ℚ
  g : ℚ
  a₀ : ℚ
  a₁ : ℚ
  b₀ : ℚ
  b₁ : ℚ
  deriving DecidableEq

private def inputs (t : Triangle) : Inputs :=
  ⟨midpointArg (colU t), midpointArg (colV t), midpointArg (colG t),
    low (colA t), high (colA t), low (colB t), high (colB t)⟩

private def logsFor (x : Inputs) : Inputs :=
  ⟨(logBounds x.u).1, (logBounds x.v).1, (logBounds x.g).1, (logBounds x.a₀).2, (logBounds x.a₁).2,
    (logBounds x.b₀).2, (logBounds x.b₁).2⟩

private def boundFrom (t : Triangle) (x L : Inputs) : ℚ :=
  let tu := tangent x.u L.u
  let tv := tangent x.v L.v
  let tg := tangent x.g L.g
  let ca := chord x.a₀ x.a₁ L.a₀ L.a₁
  let cb := chord x.b₀ x.b₁ L.b₀ L.b₁
  let g := gain t
  let l := loss t
  high (t.map fun p => assemble tu tv tg ca cb g l p.1 p.2)

private theorem bound_via {t : Triangle} {x L : Inputs} {B : ℚ}
    (hx : inputs t = x) (hL : logsFor x = L) (hB : boundFrom t x L = B) : bound t = B := by
  subst x L
  exact hB

private theorem bound_sound {t : Triangle} (ht : ValidCell t) {a b : ℝ} (hb : Inside t a b) :
    objective a b ≤ (bound t : ℝ) := by
  obtain ⟨u, v, w, hu, hv, hw, hs, rfl, rfl⟩ := hb
  refine (cellValue_sound ht hu hv hw hs).trans ?_
  rw [cellValue_blend t hs]
  have hb := (blend_bounds (s := t.map fun p => cellValue t p.1 p.2) hu hv hw hs).2
  simpa only [bound, blend, Triple.map, cast_cellValue] using hb

private def mid (p q : ℚ × ℚ) : ℚ × ℚ := ((p.1 + q.1) / 2, (p.2 + q.2) / 2)

private def subP (t : Triangle) : Triangle := ⟨t.p, mid t.p t.q, mid t.r t.p⟩
private def subQ (t : Triangle) : Triangle := ⟨mid t.p t.q, t.q, mid t.q t.r⟩
private def subR (t : Triangle) : Triangle := ⟨mid t.r t.p, mid t.q t.r, t.r⟩
private def subC (t : Triangle) : Triangle := ⟨mid t.p t.q, mid t.q t.r, mid t.r t.p⟩

private theorem inside_split {t : Triangle} {a b : ℝ} (h : Inside t a b) :
    Inside (subP t) a b ∨ Inside (subQ t) a b ∨ Inside (subR t) a b ∨ Inside (subC t) a b := by
  obtain ⟨u, v, w, hu, hv, hw, hs, rfl, rfl⟩ := h
  by_cases hp : 1 / 2 ≤ u
  · left
    refine ⟨2 * u - 1, 2 * v, 2 * w, by linarith, by positivity, by positivity, by linarith, ?_, ?_⟩
    · simp only [blend, colA, Triple.map, subP, mid, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat]
      linear_combination -(t.p.1 : ℝ) * hs
    · simp only [blend, colB, Triple.map, subP, mid, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat]
      linear_combination -(t.p.2 : ℝ) * hs
  by_cases hq : 1 / 2 ≤ v
  · right; left
    refine ⟨2 * u, 2 * v - 1, 2 * w, by positivity, by linarith, by positivity, by linarith, ?_, ?_⟩
    · simp only [blend, colA, Triple.map, subQ, mid, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat]
      linear_combination -(t.q.1 : ℝ) * hs
    · simp only [blend, colB, Triple.map, subQ, mid, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat]
      linear_combination -(t.q.2 : ℝ) * hs
  by_cases hr : 1 / 2 ≤ w
  · right; right; left
    refine ⟨2 * u, 2 * v, 2 * w - 1, by positivity, by positivity, by linarith, by linarith, ?_, ?_⟩
    · simp only [blend, colA, Triple.map, subR, mid, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat]
      linear_combination -(t.r.1 : ℝ) * hs
    · simp only [blend, colB, Triple.map, subR, mid, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat]
      linear_combination -(t.r.2 : ℝ) * hs
  right; right; right
  refine ⟨1 - 2 * w, 1 - 2 * u, 1 - 2 * v, by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
  · simp only [blend, colA, Triple.map, subC, mid, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat]
    linear_combination ((t.p.1 : ℝ) + t.q.1 + t.r.1) * hs
  · simp only [blend, colB, Triple.map, subC, mid, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat]
    linear_combination ((t.p.2 : ℝ) + t.q.2 + t.r.2) * hs

private def root : Triangle := ⟨(0, 0), (0, 1), (1 / 2, 1 / 2)⟩

private theorem inside_root {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hg : a + b ≤ 1) : Inside root a b := by
  refine ⟨1 - a - b, b - a, 2 * a, by linarith, by linarith, by positivity, by ring, ?_, ?_⟩ <;>
    norm_num [root, blend, colA, colB, Triple.map] <;> ring

private structure Stats where
  leaves : ℕ
  depth : ℕ
  worst : ℚ
  deriving DecidableEq, Repr

private def Stats.join (a b c d : Stats) : Stats :=
  ⟨a.leaves + b.leaves + c.leaves + d.leaves, 1 + max (max a.depth b.depth) (max c.depth d.depth),
    max (max a.worst b.worst) (max c.worst d.worst)⟩

private def certificate (cutoff : ℚ) : ℕ → Triangle → Option Stats
  | 0, t =>
    if ValidCell t ∧ bound t ≤ cutoff then some ⟨1, 0, bound t⟩ else none
  | k + 1, t =>
    if ValidCell t ∧ bound t ≤ cutoff then some ⟨1, 0, bound t⟩ else do
      let a ← certificate cutoff k (subP t)
      let b ← certificate cutoff k (subQ t)
      let c ← certificate cutoff k (subR t)
      let d ← certificate cutoff k (subC t)
      return Stats.join a b c d

set_option maxHeartbeats 2000000 in
private theorem certificate_sound {cutoff : ℚ} {n : ℕ} {t : Triangle} {s : Stats}
    (hc : certificate cutoff n t = some s) {a b : ℝ} (hi : Inside t a b) :
    objective a b ≤ (s.worst : ℝ) := by
  induction n generalizing t s with
  | zero =>
    rw [certificate] at hc
    by_cases h : ValidCell t ∧ bound t ≤ cutoff
    · rw [ite_eq_left h] at hc
      cases hc
      exact bound_sound h.1 hi
    · rw [ite_eq_right h] at hc
      contradiction
  | succ n ih =>
    rw [certificate] at hc
    by_cases h : ValidCell t ∧ bound t ≤ cutoff
    · rw [ite_eq_left h] at hc
      cases hc
      exact bound_sound h.1 hi
    · rw [ite_eq_right h] at hc
      cases hP : certificate cutoff n (subP t) with
      | none => simp [hP] at hc
      | some sP =>
        cases hQ : certificate cutoff n (subQ t) with
        | none => simp [hP, hQ] at hc
        | some sQ =>
          cases hR : certificate cutoff n (subR t) with
          | none => simp [hP, hQ, hR] at hc
          | some sR =>
            cases hC : certificate cutoff n (subC t) with
            | none => simp [hP, hQ, hR, hC] at hc
            | some sC =>
              rw [hP, hQ, hR, hC] at hc
              change some (Stats.join sP sQ sR sC) = some s at hc
              cases hc
              rcases inside_split hi with hi | hi | hi | hi
              · exact (ih hP hi).trans (Rat.cast_le.mpr ((le_max_left _ _).trans (le_max_left _ _)))
              · exact (ih hQ hi).trans (Rat.cast_le.mpr ((le_max_right _ _).trans (le_max_left _ _)))
              · exact (ih hR hi).trans (Rat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _)))
              · exact (ih hC hi).trans (Rat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _)))

/-- The largest of the exact rational vertex bounds at the terminal cells. -/
def certifiedWorst : ℚ := 443821100803524561 / 640000000000000000

private theorem logsFor_eq (x : Inputs) (u v g a₀ a₁ b₀ b₁ : ℚ × ℚ)
    (hu : logBounds x.u = u) (hv : logBounds x.v = v) (hg : logBounds x.g = g)
    (ha₀ : logBounds x.a₀ = a₀) (ha₁ : logBounds x.a₁ = a₁)
    (hb₀ : logBounds x.b₀ = b₀) (hb₁ : logBounds x.b₁ = b₁) :
    logsFor x = ⟨u.1, v.1, g.1, a₀.2, a₁.2, b₀.2, b₁.2⟩ := by
  simp only [logsFor, hu, hv, hg, ha₀, ha₁, hb₀, hb₁]

private theorem certificate_leaf (n : ℕ) (t : Triangle) (B : ℚ)
    (hB : bound t = B) (ht : ValidCell t) (h : B ≤ limit) :
    certificate limit n t = some ⟨1, 0, B⟩ := by
  have hp : ValidCell t ∧ bound t ≤ limit := ⟨ht, hB ▸ h⟩
  cases n <;> rw [certificate, ite_eq_left hp, hB]

private theorem certificate_node (n : ℕ) (t : Triangle) (B : ℚ) (sP sQ sR sC : Stats)
    (hB : bound t = B) (h : ¬ B ≤ limit)
    (hP : certificate limit n (subP t) = some sP) (hQ : certificate limit n (subQ t) = some sQ)
    (hR : certificate limit n (subR t) = some sR) (hC : certificate limit n (subC t) = some sC) :
    certificate limit (n + 1) t = some (sP.join sQ sR sC) := by
  have hn : ¬(ValidCell t ∧ bound t ≤ limit) := fun hp => h (hB ▸ hp.2)
  rw [certificate, ite_eq_right hn, hP, hQ, hR, hC]
  rfl

section Reflection

open Lean Meta Elab Tactic

private meta def quoteTriangle (t : Triangle) : Expr :=
  mkApp4 (mkConst ``Triple.mk [0]) (toTypeExpr (ℚ × ℚ)) (toExpr t.p) (toExpr t.q) (toExpr t.r)

private meta def quoteInputs (x : Inputs) : Expr :=
  mkAppN (mkConst ``Inputs.mk) (#[x.u, x.v, x.g, x.a₀, x.a₁, x.b₀, x.b₁].map toExpr)

private meta def quoteStats (s : Stats) : Expr :=
  mkApp3 (mkConst ``Stats.mk) (toExpr s.leaves) (toExpr s.depth) (toExpr s.worst)

-- Stage arithmetic in small kernel-checked lemmas, reusing log evaluations by input.
private meta def reduceChecked (p : Expr) : MetaM Expr := do
  let proof ← mkDecideProof p
  withOptions (Elab.async.set · false) do
    return mkConst (← mkAuxLemma [] p proof)

private meta def reflectBound (t : Triangle) : MetaM (ℚ × Expr) := do
  let tE := quoteTriangle t
  let x := inputs t
  let xE := quoteInputs x
  let L := logsFor x
  let LE := quoteInputs L
  let B := boundFrom t x L
  let BE := toExpr B
  let queries := #[x.u, x.v, x.g, x.a₀, x.a₁, x.b₀, x.b₁]
  let logs := queries.map (toExpr ∘ logBounds)
  let logProofs ← (queries.zip logs).mapM fun (q, l) => do
    reduceChecked (← mkEq (mkApp (mkConst ``logBounds) (toExpr q)) l)
  let hx ← reduceChecked (← mkEq (mkApp (mkConst ``inputs) tE) xE)
  let hL := mkAppN (mkConst ``logsFor_eq) (#[xE] ++ logs ++ logProofs)
  let hB ← reduceChecked (← mkEq (mkApp3 (mkConst ``boundFrom) tE xE LE) BE)
  return (B, mkAppN (mkConst ``bound_via) #[tE, xE, LE, BE, hx, hL, hB])

private meta def reflectCertificate (t : Triangle) (n : ℕ) : MetaM (Stats × Expr) := do
  let (B, hB) ← reflectBound t
  let tE := quoteTriangle t
  let BE := toExpr B
  let cmp ← mkAppM ``LE.le #[BE, mkConst ``limit]
  if B ≤ limit then
    let ht ← reduceChecked (mkApp (mkConst ``ValidCell) tE)
    let h ← reduceChecked cmp
    return (⟨1, 0, B⟩, mkAppN (mkConst ``certificate_leaf) #[toExpr n, tE, BE, hB, ht, h])
  else
    match n with
    | 0 => throwError "marked-sibling certificate ran out of subdivision fuel"
    | k + 1 =>
      let h ← reduceChecked (mkApp (mkConst ``Not) cmp)
      let (a, hP) ← reflectCertificate (subP t) k
      let (b, hQ) ← reflectCertificate (subQ t) k
      let (c, hR) ← reflectCertificate (subR t) k
      let (d, hC) ← reflectCertificate (subC t) k
      return (Stats.join a b c d, mkAppN (mkConst ``certificate_node)
        #[toExpr k, tE, BE, quoteStats a, quoteStats b, quoteStats c, quoteStats d, hB, h, hP, hQ, hR, hC])

elab "check_marked_sibling_certificate" : tactic => do
  let (_, proof) ← reflectCertificate root 8
  closeMainGoal `check_marked_sibling_certificate proof

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem certificate_checked :
    certificate limit 8 root = some ⟨187, 8, certifiedWorst⟩ := by
  check_marked_sibling_certificate

end Reflection

/-- The exact certificate bounds the real objective throughout the ordered triangle. -/
theorem objective_le_certifiedWorst {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hg : a + b ≤ 1) :
    objective a b ≤ (certifiedWorst : ℝ) :=
  certificate_sound certificate_checked (inside_root ha hab hg)

/-- The stated rational cutoff bounds the objective throughout the ordered triangle. -/
theorem objective_le_rational_limit {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hg : a + b ≤ 1) :
    objective a b ≤ (limit : ℝ) :=
  (objective_le_certifiedWorst ha hab hg).trans (by norm_num [certifiedWorst, limit])

/-- The desired scalar upper bound for the marked-sibling normalized increment. -/
theorem objective_le_limit {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hg : a + b ≤ 1) :
    objective a b ≤ (2 - (entropyWeight : ℝ)) / (24939 / 10000 : ℝ) := by
  have h : (limit : ℝ) = (2 - (entropyWeight : ℝ)) / (24939 / 10000 : ℝ) := by
    norm_num [limit, entropyWeight]
  rw [← h]
  exact objective_le_rational_limit ha hab hg

private theorem objective_swap_le {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    objective a b ≤ objective b a := by
  rcases eq_or_lt_of_le hba with rfl | hlt
  · rfl
  have ha : 0 ≤ a := hb.trans hlt.le
  have hmark : 9 * b < 10 * a := by linarith
  have he : 0 ≤ (massWeight : ℝ) := by norm_num [massWeight]
  unfold objective
  rw [add_comm b a, ite_eq_left hmark]
  by_cases hm : 10 * b > 9 * a
  · rw [ite_eq_left hm]
    linarith [mul_le_mul_of_nonneg_left hlt.le he]
  · rw [ite_eq_right hm]
    linarith [mul_nonneg he ha]

/-- The same certified bound holds for both orders of the real split lengths. -/
theorem objective_le_certifiedWorst_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg : a + b ≤ 1) : objective a b ≤ (certifiedWorst : ℝ) := by
  rcases le_total a b with hab | hba
  · exact objective_le_certifiedWorst ha hab hg
  · exact (objective_swap_le hb hba).trans (objective_le_certifiedWorst hb hba (add_comm a b ▸ hg))

/-- The normalized increment bound for every nonnegative real split with total at most one. -/
theorem objective_le_limit_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg : a + b ≤ 1) : objective a b ≤ (2 - (entropyWeight : ℝ)) / (24939 / 10000 : ℝ) :=
  (objective_le_certifiedWorst_nonneg ha hb hg).trans (by norm_num [certifiedWorst, entropyWeight])

end MarkedSibling

#print axioms MarkedSibling.objective_le_limit
#print axioms MarkedSibling.objective_le_limit_nonneg
