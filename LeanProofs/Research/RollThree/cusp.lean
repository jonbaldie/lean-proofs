import Std

/-!
# The cubic detuning window for the RollThree trace pair

For the quiet word `000101001000111010110111` and growing word
`010100110000101011001111`, take the two trace characters on the slice
`tr A = 0` as scalar definitions. Here `y = tr B` and `z = tr (AB)`.
All limits below use field-valued thresholds and hold over any linearly
ordered field. No completeness or Archimedean hypothesis is needed.

Write `w = 1/z` and `y = 1+c w³`. The amplitude whose square is subtracted
from 2 becomes `c(1+c w³)(2+c w³)(1-w²)`. Its constant and quadratic
terms decide the quiet window, including its two critical rays. Multiplying
the growing trace by `w²` also removes its pole, leaving constant term 1.
-/

namespace RollThree.Cusp

open Lean.Grind Std
open OrderedRing Field.IsOrdered

variable {K : Type u} [Field K]

def amplitude (y z : K) : K := y*z*(y^2-1)*(z^2-1)
def Q (y z : K) : K := 2 - (amplitude y z)^2
def T (y z : K) : K := Q y z + y^2*(y^2+z^2-4)*((y^2-1)*(z^2-1)+1)^2

def detuned (c z : K) : K := 1 + c/z^3

theorem resonant (z : K) : Q 1 z = 2 ∧ T 1 z = z^2-1 := by
  unfold Q T amplitude
  simp only [Q, amplitude]
  constructor <;> grind

private def ampPoly (c w : K) : K := c*(1+c*w^3)*(2+c*w^3)*(1-w^2)
private def ampCorrection (c w : K) : K := c*(-2+c*w*(3+c*w^3)*(1-w^2))
private def quietPoly (c w : K) : K := 2-(ampPoly c w)^2
private def marginPoly (c w : K) : K := -(ampCorrection c w)*(ampPoly c w+2*c)
private def growingPoly (c w : K) : K :=
  let y := 1+c*w^3
  let h := c*w*(2+c*w^3)*(1-w^2)
  w^2*quietPoly c w + y^2*(1+(y^2-4)*w^2)*(h+1)^2

private theorem amp_split (c w : K) :
    ampPoly c w = 2*c+w^2*ampCorrection c w := by
  unfold ampPoly ampCorrection
  grind

private theorem quiet_split (c w : K) :
    quietPoly c w - (2-4*c^2) = w^2*marginPoly c w := by
  unfold quietPoly marginPoly
  have h := amp_split c w
  calc
    _ = -(ampPoly c w-2*c)*(ampPoly c w+2*c) := by grind
    _ = _ := by rw [show ampPoly c w-2*c = w^2*ampCorrection c w by grind]; grind

private theorem normalized (c z : K) (hz : z ≠ 0) :
    Q (detuned c z) z = quietPoly c z⁻¹ ∧
    T (detuned c z) z / z^2 = growingPoly c z⁻¹ ∧
    z^2*(Q (detuned c z) z-(2-4*c^2)) = marginPoly c z⁻¹ := by
  let w := z⁻¹
  have hw : w*z = 1 := Field.inv_mul_cancel hz
  have hw2 : w^2*z^2 = 1 := by
    calc
      _ = (w*z)^2 := by grind
      _ = 1 := by rw [hw]; grind
  have hy : detuned c z = 1+c*w^3 := by
    rw [detuned, Field.div_eq_mul_inv, Field.inv_pow]
  have hh : ((detuned c z)^2-1)*(z^2-1) = c*w*(2+c*w^3)*(1-w^2) := by
    rw [hy]
    calc
      _ = c*w*(2+c*w^3)*(w^2*z^2-w^2) := by grind
      _ = _ := by rw [hw2]
  have ha : amplitude (detuned c z) z = ampPoly c w := by
    unfold amplitude ampPoly
    rw [show detuned c z*z*((detuned c z)^2-1)*(z^2-1) =
      detuned c z*(z*(((detuned c z)^2-1)*(z^2-1))) by grind, hh, hy]
    calc
      _ = c*(1+c*w^3)*(2+c*w^3)*(1-w^2)*(w*z) := by grind
      _ = _ := by rw [hw, Semiring.mul_one]
  have hq : Q (detuned c z) z = quietPoly c w := by rw [Q, ha, quietPoly]
  refine ⟨hq, ?_, ?_⟩
  · rw [T, hq, hh, hy, Field.div_eq_mul_inv, Field.inv_pow]
    change (_ + _)*w^2 = growingPoly c w
    unfold growingPoly
    dsimp only
    generalize 1+c*w^3 = y
    generalize c*w*(2+c*w^3)*(1-w^2) = h
    calc
      _ = w^2*quietPoly c w + y^2*(w^2*z^2+(y^2-4)*w^2)*(h+1)^2 := by grind
      _ = _ := by rw [hw2]
  · rw [hq, quiet_split]
    change z^2*(w^2*_) = _
    rw [← Semiring.mul_assoc, CommSemiring.mul_comm (z^2), hw2, Semiring.one_mul]

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- All sufficiently large positive field elements satisfy the predicate. -/
def Eventually (P : K → Prop) : Prop := ∃ Z : K, 0 < Z ∧ ∀ z, Z < z → P z

/-- Elementary two-sided epsilon definition of convergence at positive infinity. -/
def AtTop (f : K → K) (a : K) : Prop :=
  ∀ ε : K, 0 < ε → Eventually fun z => -ε < f z-a ∧ f z-a < ε

private theorem eventually_and {P S : K → Prop} (h : Eventually P) (k : Eventually S) :
    Eventually fun z => P z ∧ S z := by
  obtain ⟨A, hA, ha⟩ := h
  obtain ⟨B, hB, hb⟩ := k
  exact ⟨A+B, by grind, fun z hz => ⟨ha z (by grind), hb z (by grind)⟩⟩

omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem eventually_mono {P S : K → Prop} (h : Eventually P)
    (k : ∀ z, P z → S z) : Eventually S := by
  obtain ⟨A, hA, ha⟩ := h
  exact ⟨A, hA, fun z hz => k z (ha z hz)⟩

/-- A bound on the absolute value, written without a choice of maximum. -/
private def Band (x b : K) := -b ≤ x ∧ x ≤ b

private theorem band_mul {a b x y : K} (hx : Band x a) (hy : Band y b) :
    Band (x*y) (a*b) := by
  obtain ⟨_, _⟩ := hx
  obtain ⟨_, _⟩ := hy
  have := mul_nonneg (show 0 ≤ a-x by grind) (show 0 ≤ b-y by grind)
  have := mul_nonneg (show 0 ≤ a+x by grind) (show 0 ≤ b+y by grind)
  have := mul_nonneg (show 0 ≤ a-x by grind) (show 0 ≤ b+y by grind)
  have := mul_nonneg (show 0 ≤ a+x by grind) (show 0 ≤ b-y by grind)
  unfold Band
  grind

/-- For 0 ≤ w ≤ 1, the error is at most C w; C may depend on the polynomial. -/
private def LinearError (f : K → K) (a : K) : Prop :=
  ∃ C : K, 0 < C ∧ ∀ w, 0 ≤ w → w ≤ 1 → Band (f w-a) (C*w)

private theorem error_const (a : K) : LinearError (fun _ => a) a := by
  refine ⟨1, zero_lt_one, fun w hw _ => ?_⟩
  unfold Band
  grind

private theorem error_var : LinearError (fun w : K => w) 0 := by
  refine ⟨1, zero_lt_one, fun w hw _ => ?_⟩
  unfold Band
  grind

private theorem error_add {f g : K → K} {a b : K} (hf : LinearError f a)
    (hg : LinearError g b) : LinearError (fun w => f w+g w) (a+b) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  refine ⟨C+D, by grind, fun w hw hw' => ?_⟩
  obtain ⟨_, _⟩ := hf w hw hw'
  obtain ⟨_, _⟩ := hg w hw hw'
  unfold Band
  grind

private theorem error_sub {f g : K → K} {a b : K} (hf : LinearError f a)
    (hg : LinearError g b) : LinearError (fun w => f w-g w) (a-b) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  refine ⟨C+D, by grind, fun w hw hw' => ?_⟩
  obtain ⟨_, _⟩ := hf w hw hw'
  obtain ⟨_, _⟩ := hg w hw hw'
  unfold Band
  grind

private theorem const_band (x : K) : Band x (1+x^2) := by
  have := sq_nonneg (a := x-1)
  have := sq_nonneg (a := x+1)
  have := sq_nonneg (a := x)
  unfold Band
  grind

private theorem error_mul {f g : K → K} {a b : K} (hf : LinearError f a)
    (hg : LinearError g b) : LinearError (fun w => f w*g w) (a*b) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  let A := 1+a^2
  let B := 1+b^2
  have ha : Band a A := const_band a
  have hb : Band b B := const_band b
  have hA : 0 < A := by dsimp [A]; have := sq_nonneg (a := a); grind
  have hB : 0 < B+D := by dsimp [B]; have := sq_nonneg (a := b); grind
  refine ⟨C*(B+D)+A*D, by have := mul_pos hC hB; have := mul_pos hA hD; grind, ?_⟩
  intro w hw hw'
  have eg := hg w hw hw'
  have gbound : Band (g w) (B+D) := by
    have := mul_le_mul_of_nonneg_left hw' (Preorder.le_of_lt hD)
    obtain ⟨_, _⟩ := eg
    obtain ⟨_, _⟩ := hb
    unfold Band
    grind
  obtain ⟨_, _⟩ := band_mul (hf w hw hw') gbound
  obtain ⟨_, _⟩ := band_mul ha eg
  unfold Band
  grind

private theorem error_pow {f : K → K} {a : K} (hf : LinearError f a) (n : Nat) :
    LinearError (fun w => f w^n) (a^n) := by
  induction n with
  | zero => simpa only [Semiring.pow_zero] using error_const (1 : K)
  | succ n ih => simpa only [Semiring.pow_succ] using error_mul ih hf

private theorem error_neg {f : K → K} {a : K} (hf : LinearError f a) :
    LinearError (fun w => -(f w)) (-a) := by
  simpa only [Ring.sub_eq_add_neg, AddCommMonoid.zero_add] using error_sub (error_const 0) hf

-- The recursion follows just the displayed polynomial operations.
local syntax "poly_error" : tactic
local macro_rules
  | `(tactic| poly_error) => `(tactic|
    first
    | exact error_var
    | exact error_const _
    | apply error_add <;> poly_error
    | apply error_sub <;> poly_error
    | apply error_mul <;> poly_error
    | apply error_pow <;> poly_error
    | apply error_neg <;> poly_error)

private theorem poly_errors (c : K) :
    LinearError (quietPoly c) (2-4*c^2) ∧ LinearError (growingPoly c) 1 ∧
    LinearError (marginPoly c) (8*c^2) := by
  have q : LinearError (quietPoly c) (quietPoly c 0) := by
    unfold quietPoly ampPoly
    poly_error
  have t : LinearError (growingPoly c) (growingPoly c 0) := by
    unfold growingPoly quietPoly ampPoly
    dsimp only
    poly_error
  have m : LinearError (marginPoly c) (marginPoly c 0) := by
    unfold marginPoly ampCorrection ampPoly
    poly_error
  rw [show quietPoly c 0 = 2-4*c^2 by unfold quietPoly ampPoly; grind] at q
  rw [show growingPoly c 0 = 1 by unfold growingPoly quietPoly ampPoly; dsimp only; grind] at t
  rw [show marginPoly c 0 = 8*c^2 by unfold marginPoly ampPoly ampCorrection; grind] at m
  exact ⟨q, t, m⟩

private theorem error_limit {f g : K → K} {a : K} (hf : LinearError f a)
    (hg : ∀ z : K, 0 < z → g z = f z⁻¹) : AtTop g a := by
  obtain ⟨C, hC, hf⟩ := hf
  intro ε he
  have hi := inv_pos_iff.mpr he
  have hCe := mul_pos hC hi
  refine ⟨1+C*ε⁻¹, by grind, fun z hz => ?_⟩
  have hz0 : 0 < z := by grind
  have hw := inv_pos_iff.mpr hz0
  have hw1 : z⁻¹ ≤ 1 := by
    have := mul_lt_mul_of_pos_right (show 1 < z by grind) hw
    rw [Field.mul_inv_cancel (Preorder.ne_of_gt hz0), Semiring.one_mul] at this
    exact Preorder.le_of_lt this
  obtain ⟨hl, hu⟩ := hf z⁻¹ (Preorder.le_of_lt hw) hw1
  have hs : C*z⁻¹ < ε := (mul_inv_lt_iff_lt_mul C ε hz0).mpr (by
    have := (mul_inv_lt_iff_lt_mul C z he).mp (show C*ε⁻¹ < z by grind)
    grind)
  dsimp only
  rw [hg z hz0]
  grind

/-- Cubic scaling and the first quiet-trace correction, in the original z coordinate. -/
theorem cubic_limits (c : K) :
    AtTop (fun z => Q (detuned c z) z) (2-4*c^2) ∧
    AtTop (fun z => T (detuned c z) z/z^2) 1 ∧
    AtTop (fun z => z^2*(Q (detuned c z) z-(2-4*c^2))) (8*c^2) := by
  obtain ⟨q, t, m⟩ := poly_errors c
  exact ⟨error_limit q (fun z hz => (normalized c z (Preorder.ne_of_gt hz)).1),
    error_limit t (fun z hz => (normalized c z (Preorder.ne_of_gt hz)).2.1),
    error_limit m (fun z hz => (normalized c z (Preorder.ne_of_gt hz)).2.2)⟩

private theorem eventually_gt {f : K → K} {a b : K} (h : AtTop f a) (hb : b < a) :
    Eventually fun z => b < f z :=
  eventually_mono (h (a-b) (by grind)) fun z ⟨hl, _⟩ => by grind

private theorem eventually_lt {f : K → K} {a b : K} (h : AtTop f a) (hb : a < b) :
    Eventually fun z => f z < b :=
  eventually_mono (h (b-a) (by grind)) fun z ⟨_, hu⟩ => by grind

private theorem square_window (x r : K) (hr : 0 < r) :
    x^2 < r^2 ↔ -r < x ∧ x < r := by
  have h := mul_pos_iff (a := r-x) (b := r+x)
  grind

private theorem square_pos {x : K} (hx : x ≠ 0) : 0 < x^2 := by
  have h := mul_pos_iff (a := x) (b := x)
  grind

private theorem growing_gt_two {f : K → K} (ht : AtTop (fun z => f z/z^2) 1) :
    Eventually fun z => 2 < f z := by
  obtain ⟨Z, hZ, h⟩ := eventually_gt (b := 1/2) ht (by grind)
  refine ⟨Z+3, by grind, fun z hz => ?_⟩
  have hz3 : 3 < z := by grind
  have hsq := mul_pos (show 0 < z-3 by grind) (show 0 < z+3 by grind)
  have hz2 : 0 < z^2 := by grind
  have hh := h z (show Z < z by grind)
  change 1/2 < f z/z^2 at hh
  rw [Field.div_eq_mul_inv (f z)] at hh
  have hh' := (lt_mul_inv_iff_mul_lt _ _ hz2).mp hh
  grind

/-- On either critical ray the scaled distance from the negative wall tends to eight. -/
theorem boundary_margin {c : K} (hc : c^2 = 1) :
    AtTop (fun z => z^2*(Q (detuned c z) z+2)) 8 := by
  have h := (cubic_limits c).2.2
  rw [hc, show (2-4*(1 : K)) = -2 by grind, show 8*(1 : K) = 8 by grind] at h
  simpa only [Ring.sub_eq_add_neg, AddCommGroup.neg_neg] using h

/-- For any fixed nonzero scaled detuning the growing trace exceeds two.
The quiet trace lies strictly between -2 and 2 on the closed punctured unit
window and strictly below -2 outside it. At c = 0 use `resonant`. -/
theorem cubic_stability_window (c : K) (hc : c ≠ 0) :
    Eventually fun z =>
      2 < T (detuned c z) z ∧
      ((-1 ≤ c ∧ c ≤ 1) → -2 < Q (detuned c z) z ∧ Q (detuned c z) z < 2) ∧
      ((c < -1 ∨ 1 < c) → Q (detuned c z) z < -2) := by
  obtain ⟨hq, ht, _⟩ := cubic_limits c
  have hg := growing_gt_two ht
  have hu := eventually_lt (b := 2) hq (by have := square_pos hc; grind)
  have hs := square_window c 1 zero_lt_one
  rcases LinearOrder.trichotomy (c^2) 1 with hi | he | ho
  · have hl := eventually_gt (b := -2) hq (by grind)
    exact eventually_mono (eventually_and hg (eventually_and hl hu))
      fun z ⟨hg, hl, hu⟩ => ⟨hg, fun _ => ⟨hl, hu⟩, by grind⟩
  · have hm := eventually_gt (b := 0) (boundary_margin he) (by grind)
    have hl := eventually_mono hm fun z h => by
      have hn := sq_nonneg (a := z)
      have hp := mul_pos_iff (a := z^2) (b := Q (detuned c z) z+2)
      exact (show -2 < Q (detuned c z) z by grind)
    have he' : c = 1 ∨ c = -1 := by
      have hz : (c-1)*(c+1) = 0 := by grind
      have := Field.of_mul_eq_zero hz
      grind
    exact eventually_mono (eventually_and hg (eventually_and hl hu))
      fun z ⟨hg, hl, hu⟩ => ⟨hg, fun _ => ⟨hl, hu⟩, by grind⟩
  · have hl := eventually_lt (b := -2) hq (by grind)
    have outside : ¬(-1 ≤ c ∧ c ≤ 1) := by
      intro ⟨h₁, h₂⟩
      have := mul_nonneg (show 0 ≤ 1-c by grind) (show 0 ≤ 1+c by grind)
      grind
    exact eventually_mono (eventually_and hg hl) fun z ⟨hg, hl⟩ =>
      ⟨hg, fun h => (outside h).elim, fun _ => hl⟩

/-- Exact finite width of the local window. The positive denominator is
`y(y+1) z(z²-1)`, asymptotic to `2z³` near `y = 1`. The two inequalities
in the bracket are strict; the puncture removes the trace-two resonance. -/
theorem exact_width {y z : K} (hy : 0 < y) (hz : 1 < z) :
    let r := 2/(y*(y+1)*z*(z^2-1))
    (-2 < Q y z ∧ Q y z < 2) ↔ y ≠ 1 ∧ -r < y-1 ∧ y-1 < r := by
  let d := y*(y+1)*z*(z^2-1)
  have hz2 := mul_pos (show 0 < z-1 by grind) (show 0 < z+1 by grind)
  have hd : 0 < d := mul_pos (mul_pos (mul_pos hy (by grind)) (by grind)) (by grind)
  have ha : amplitude y z = (y-1)*d := by unfold amplitude d; grind
  have hs := square_window (amplitude y z) 2 (by grind)
  have hlo := (mul_lt_mul_iff_of_pos_right (a := -(2/d)) (b := y-1) hd)
  have hhi := (mul_lt_mul_iff_of_pos_right (a := y-1) (b := 2/d) hd)
  have hdiv : (2/d)*d = 2 := by
    rw [Field.div_eq_mul_inv, Semiring.mul_assoc, Field.inv_mul_cancel (Preorder.ne_of_gt hd),
      Semiring.mul_one]
  have hab : amplitude y z ≠ 0 ↔ y ≠ 1 := by
    constructor
    · intro h e
      apply h
      rw [ha, e]
      grind
    · intro h e
      have := Field.of_mul_eq_zero (ha.symm.trans e)
      grind
  change (-2 < Q y z ∧ Q y z < 2) ↔ y ≠ 1 ∧ -(2/d) < y-1 ∧ y-1 < 2/d
  unfold Q
  constructor
  · intro ⟨hl, hu⟩
    have hn : amplitude y z ≠ 0 := by intro he; rw [he] at hu; grind
    obtain ⟨h₁, h₂⟩ := hs.mp (by grind)
    exact ⟨hab.mp hn, hlo.mp (by grind), hhi.mp (by grind)⟩
  · intro ⟨hne, h₁, h₂⟩
    have hb := hs.mpr ⟨by have := hlo.mpr h₁; grind, by have := hhi.mpr h₂; grind⟩
    have := square_pos (hab.mpr hne)
    grind

/-- Fifth-order perturbation of a critical ray. Its sign decides whether
the quiet trace has crossed the negative wall when `s*b ≠ 1`. -/
theorem fifth_order_boundary (s b : K) (hs : s^2 = 1) :
    let y := fun z : K => 1+s/z^3+b/z^5
    AtTop (fun z => z^2*(Q (y z) z+2)) (8*(1-s*b)) ∧
    AtTop (fun z => T (y z) z/z^2) 1 := by
  let C := fun w : K => s+b*w^2
  let M := fun w : K => marginPoly (C w) w-4*b*(2*s+b*w^2)
  have hM : LinearError M (M 0) := by
    unfold M C marginPoly ampCorrection ampPoly
    poly_error
  have hT : LinearError (fun w => growingPoly (C w) w) (growingPoly (C 0) 0) := by
    unfold growingPoly quietPoly ampPoly C
    dsimp only
    poly_error
  have hM0 : M 0 = 8*(1-s*b) := by
    unfold M C marginPoly ampCorrection ampPoly
    grind
  have hT0 : growingPoly (C 0) 0 = 1 := by
    unfold growingPoly quietPoly ampPoly
    dsimp only
    grind
  rw [hM0] at hM
  rw [hT0] at hT
  have hy (z : K) : 1+s/z^3+b/z^5 = detuned (C z⁻¹) z := by
    simp only [detuned, C, Field.div_eq_mul_inv, Field.inv_pow]
    grind
  dsimp only
  constructor
  · apply error_limit hM
    intro z hz
    rw [hy]
    let w := z⁻¹
    have hw : z*w = 1 := Field.mul_inv_cancel (Preorder.ne_of_gt hz)
    have hw2 : z^2*w^2 = 1 := by
      calc
        _ = (z*w)^2 := by grind
        _ = 1 := by rw [hw]; grind
    have h := (normalized (C w) z (Preorder.ne_of_gt hz)).2.2
    have step : z^2*((C w)^2-1) = b*(2*s+b*w^2) := by
      calc
        _ = z^2*(s^2-1)+(z^2*w^2)*b*(2*s+b*w^2) := by unfold C; grind
        _ = _ := by rw [hw2, hs]; grind
    change z^2*(Q (detuned (C w) z) z+2) = marginPoly (C w) w-4*b*(2*s+b*w^2)
    grind
  · apply error_limit hT
    intro z hz
    rw [hy]
    exact (normalized _ _ (Preorder.ne_of_gt hz)).2.1

end RollThree.Cusp
