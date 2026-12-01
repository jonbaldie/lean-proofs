import LeanProofs.Research.RollThree.character
import LeanProofs.Research.RollThree.cusp
import LeanProofs.Research.RollThree.counts
import LeanProofs.Research.RollThree.windows
import LeanProofs.Research.RollSpectrum.WeakThreshold

/-! # Physical coordinates for cubic detuning

In normalized angle/velocity coordinates only the third cell changes. At pump depth
`n`, the two ends of the active block multiply its upper and lower off-diagonal
entries by reciprocal factors. This accounts for the scale in the character
coordinates `x = tr A`, `y = tr B`, `z = tr (AB)` used for the 24-bit words.
The common guard and the entire schedule of cell labels are independent of phase.
-/

namespace RollThree.Detuned

open Lean.Grind Std RollSpectrum
open Cells (Cell Mat J monodromy oscillatorStep)
open GuardCells (guardedMacroWord guardedRealize periodicStream)

section Field

variable {K : Type u} [Field K]

/-- The guard and pump are the original quarter-turn and three-quarter-turn cells. -/
abbrev cellMatrix (q r c s : K) := Character.detunedCell q (oscillatorStep r c s)

/-- Chronologically the inverse pump acts first. -/
abbrev active (q r c s : K) (n : Nat) := Character.sandwich q (oscillatorStep r c s) n

theorem pump_inverse {q : K} (hq : q ≠ 0) (n : Nat) :
    ((WeakCells.D q).pow n).mul ((WeakCells.Di q).pow n) = Mat.one ∧
    ((WeakCells.Di q).pow n).mul ((WeakCells.D q).pow n) = Mat.one := by
  constructor <;> apply Mat.pow_mul_pow_eq_one <;> apply Mat.ext_mat <;>
    simp only [WeakCells.D, WeakCells.Di, Mat.mul, Mat.one] <;> grind

theorem guarded_letter (q r c s : K) (k n : Nat) (bit : Bool) :
    monodromy (cellMatrix q r c s) (guardedMacroWord k n bit) =
      Character.letter J (active q r c s n) bit :=
  Character.macro_transfer q (oscillatorStep r c s) k n bit

/-- Last cell on the left, for any chronological coarse word, including both seeds. -/
theorem physical_transfer (q r c s : K) (k n : Nat) (word : List Bool) :
    monodromy (cellMatrix q r c s) (guardedRealize k n word) =
      monodromy (Character.letter J (active q r c s n)) word :=
  Character.guarded_transfer q (oscillatorStep r c s) k n word

theorem physical_det {q r c s : K} (hq : q ≠ 0) (hr : r ≠ 0)
    (hphase : c ^ 2 + s ^ 2 = 1) (word : List Cell) :
    (monodromy (cellMatrix q r c s) word).det = 1 := by
  apply Cells.det_monodromy
  intro cell
  cases cell <;> simp only [cellMatrix, Character.detunedCell, WeakCells.C, J, oscillatorStep, Mat.det] <;>
    grind [Field.div_eq_mul_inv]

theorem active_entries {q : K} (hq : q ≠ 0) (r c s : K) (n : Nat) :
    let t := q ^ (2 * n)
    active q r c s n = ⟨c, s * t / r, -(s * r) / t, c⟩ := by
  dsimp only
  rw [active, Character.sandwich_entries hq]
  apply Mat.ext_mat <;> simp only [oscillatorStep] <;> grind [Field.div_eq_mul_inv]

/-- These are exactly the determinant and trace inputs of the scalar character theorem. -/
theorem character_coordinates {q r c s : K} (hq : q ≠ 0) (hr : r ≠ 0)
    (hphase : c ^ 2 + s ^ 2 = 1) (n : Nat) :
    let B := active q r c s n
    let t := q ^ (2 * n)
    (J : Mat K).det = 1 ∧ B.det = 1 ∧ (J : Mat K).trace = 0 ∧
      B.trace = 2 * c ∧ (J.mul B).trace = -s * (t / r + r / t) := by
  dsimp only
  have hd := physical_det hq hr hphase (guardedMacroWord 0 n true)
  rw [guarded_letter] at hd
  refine ⟨?_, hd, ?_, ?_, ?_⟩
  all_goals first | rw [active_entries hq] | skip
  all_goals simp only [J, Mat.det, Mat.mul, Mat.trace] <;> grind [Field.div_eq_mul_inv]

/-- The character and cusp formulas applied to the same physical lists counted below. -/
theorem physical_word_traces {q r c s : K} (hq : q ≠ 0) (hr : r ≠ 0)
    (hphase : c^2 + s^2 = 1) (k n : Nat) :
    let y := 2*c
    let t := q^(2*n)
    let z := -s*(t/r+r/t)
    let trace := fun seed => (monodromy (cellMatrix q r c s) (guardedRealize k n seed)).trace
    trace quietSeed = Cusp.Q y z ∧ trace growingSeed = Cusp.T y z := by
  let R := oscillatorStep r c s
  have hd : R.det = 1 := by
    simp only [R, oscillatorStep, Mat.det]
    grind [Field.div_eq_mul_inv]
  have hy : R.trace = 2*c := by simp only [R, oscillatorStep, Mat.trace]; grind
  have hz : Character.mixedTrace q R n = -s*(q^(2*n)/r+r/q^(2*n)) := by
    simp only [Character.mixedTrace, R, oscillatorStep, Field.div_eq_mul_inv]
    grind only
  obtain ⟨hQ, hT⟩ := Character.guarded_discriminants hq hd k n
  rw [hQ, hy, hz] at hT
  rw [hy, hz] at hQ
  exact ⟨hQ, hT⟩

/-- With common dwell Δ, shifting the physical frequency by δ shifts its phase by Δδ
and its normalized frequency ratio by δ / ωJ. -/
theorem detuned_frequency (ωJ ωR δ Δ : K) :
    (ωR + δ) / ωJ = ωR / ωJ + δ / ωJ ∧
    (ωR + δ) * Δ = ωR * Δ + Δ * δ := by
  constructor <;> grind [Field.div_eq_mul_inv]

end Field

/-- Each alphabet is one common readout on the two actual guarded lists. This includes
the detuned restoring stiffness and any joint event on the three observed windows. -/
theorem physical_window_counts (readout : Cell → α) (k n : Nat) {w₀ w₁ w₂ : Nat}
    (h₀ : w₀ ≤ 4*k) (h₁ : w₁ ≤ 4*k) (h₂ : w₂ ≤ 4*k) (a b : Nat)
    (event : List α → List α → List α → Bool) :
    let count := fun seed =>
      let cells := guardedRealize k n seed
      windowTripleCount cells.length (fun i => readout (periodicStream .j cells i))
        w₀ w₁ w₂ a b event
    count quietSeed = count growingSeed := by
  dsimp only
  simp only [windowTripleCount_map _ _ readout]
  exact guardedRealize_windowTripleCount_eq (u := quietSeed) (v := growingSeed)
    rfl seeds_tripleCounts_eq k n h₀ h₁ h₂ a b _

open OrderedRing Field.IsOrdered WeakThreshold
attribute [local instance] Semiring.natCast

section Scaling

variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K] [DecidableLT K]

/-- Absolute value on the scalar ordered field. -/
def magnitude (x : K) := if x < 0 then -x else x

private theorem mag_bounds (x : K) : -magnitude x ≤ x ∧ x ≤ magnitude x := by
  unfold magnitude
  split <;> grind

private theorem mag_nonneg (x : K) : 0 ≤ magnitude x := by
  have := mag_bounds x
  grind

private theorem mag_le {x e : K} (h₁ : -e ≤ x) (h₂ : x ≤ e) : magnitude x ≤ e := by
  unfold magnitude
  split <;> grind

private theorem mag_add (x y : K) : magnitude (x+y) ≤ magnitude x + magnitude y := by
  have := mag_bounds x
  have := mag_bounds y
  apply mag_le <;> grind

private theorem mag_mul (x y : K) : magnitude (x*y) = magnitude x * magnitude y := by
  unfold magnitude
  have h := mul_nonneg_iff (a := x) (b := y)
  have h' := mul_pos_iff (a := x) (b := y)
  split <;> split <;> split <;> grind

private theorem mag_diff (x y : K) : magnitude (x-y) = magnitude (y-x) := by
  unfold magnitude
  split <;> split <;> grind

private theorem mag_of_nonneg {x : K} (h : 0 ≤ x) : magnitude x = x := by
  unfold magnitude
  split <;> grind

omit [DecidableLT K] in
/-- For the original frequency lift and dwell π/2, the third cell's phase is a
whole number of turns plus π/3 + (π/2)δ. Both equalities use the same δ. -/
theorem fixed_dwell_phase (h : Nat) (pi δ : K) :
    let ωJ := (WeakCells.frequency h .j : K)
    let ωR := (WeakCells.frequency h .r : K)
    (ωR+δ)/ωJ = WeakCells.r h + δ/ωJ ∧
      (ωR+δ)*(pi/2) = (h : K)*(2*pi) + pi/3 + (pi/2)*δ := by
  have hh : 0 ≤ (h : K) := natCast_nonneg
  have hj : 4*(h : K)+1 ≠ 0 := by grind
  obtain ⟨_,hr⟩ := WeakCells.frequency_ratios (K := K) h hj
  dsimp only
  refine ⟨(detuned_frequency _ _ δ (pi/2)).1.trans ?_, ?_⟩
  · rw [hr]
  · rw [WeakCells.frequency_r]
    grind

/-- Epsilon convergence, using the existing natural-index eventual quantifier. -/
def Converges (f : Nat → K) (a : K) : Prop :=
  ∀ ε : K, 0 < ε → Eventually (fun n => magnitude (f n - a) < ε)

private theorem ev_map {P Q : Nat → Prop} (hp : Eventually P) (h : ∀ n, P n → Q n) :
    Eventually Q := by
  obtain ⟨N, hN⟩ := hp
  exact ⟨N, fun n hn => h n (hN n hn)⟩

private theorem ev_zip {P Q : Nat → Prop} (hp : Eventually P) (hq : Eventually Q) :
    Eventually (fun n => P n ∧ Q n) := by
  obtain ⟨N, hN⟩ := hp
  obtain ⟨M, hM⟩ := hq
  exact ⟨max N M, fun n hn => ⟨hN n (by omega), hM n (by omega)⟩⟩

omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem Converges.replace {f g : Nat → K} {a : K} (h : Converges f a)
    (he : Eventually (fun n => f n = g n)) : Converges g a := by
  intro ε hε
  exact ev_map (ev_zip (h ε hε) he) fun _ ⟨h₁,h₂⟩ => h₂ ▸ h₁

theorem converges_const (a : K) : Converges (fun _ => a) a := by
  intro ε hε
  refine ⟨0, fun _ _ => ?_⟩
  simp only [show a - a = 0 by grind, mag_of_nonneg (show (0 : K) ≤ 0 by grind)]
  exact hε

private theorem Converges.add {f g : Nat → K} {a b : K} (hf : Converges f a)
    (hg : Converges g b) : Converges (fun n => f n + g n) (a+b) := by
  intro ε hε
  have hh : 0 < ε / 2 := by grind
  apply ev_map (ev_zip (hf _ hh) (hg _ hh))
  intro n ⟨h₁,h₂⟩
  change magnitude ((f n + g n) - (a + b)) < ε
  rw [show f n + g n - (a+b) = (f n-a)+(g n-b) by grind]
  have := mag_add (f n-a) (g n-b)
  grind

private theorem Converges.mul {f g : Nat → K} {a b : K} (hf : Converges f a)
    (hg : Converges g b) : Converges (fun n => f n * g n) (a*b) := by
  intro ε hε
  let M := magnitude a + magnitude b + 2
  have ha := mag_nonneg a
  have hb := mag_nonneg b
  have hM : 0 < M := by dsimp [M]; grind
  have hsmall := mul_pos (show 0 < ε/2 by grind) (inv_pos_iff.mpr hM)
  apply ev_map (ev_zip (ev_zip (hf _ hsmall) (hg _ hsmall)) (hg 1 zero_lt_one))
  intro n ⟨⟨h₁,h₂⟩,h₃⟩
  have e : ε / 2 * M⁻¹ * M = ε / 2 := by grind
  have bound : magnitude (g n) ≤ M := by
    have := mag_add (g n-b) b
    rw [show g n-b+b = g n by grind] at this
    dsimp [M]; grind
  have boundA : magnitude a ≤ M := by dsimp [M]; grind
  have p₁ := mul_le_mul_of_nonneg_left bound (mag_nonneg (f n-a))
  have p₂ := mul_le_mul_of_nonneg_right boundA (mag_nonneg (g n-b))
  have e₁ := mul_lt_mul_of_pos_right h₁ hM
  have e₂ := mul_lt_mul_of_pos_right h₂ hM
  change magnitude (f n*g n-a*b) < ε
  rw [show f n*g n-a*b = (f n-a)*g n + a*(g n-b) by grind]
  have h := mag_add ((f n-a)*g n) (a*(g n-b))
  rw [mag_mul, mag_mul] at h
  grind

private theorem Converges.cube {f : Nat → K} {a : K} (h : Converges f a) :
    Converges (fun n => (f n)^3) (a^3) := by
  simpa only [Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul] using (h.mul h).mul h

/-- Transfer an error estimate across a factor bounded away from zero. -/
private theorem converges_of_bound {f g : Nat → K} {a b d : K} (hd : 0 < d)
    (hg : Converges g b)
    (h : Eventually fun n => magnitude (f n - a) * d ≤ magnitude (g n - b)) :
    Converges f a := by
  intro ε hε
  apply ev_map (ev_zip h (hg _ (mul_pos hε hd)))
  intro n ⟨h₁,h₂⟩
  exact (mul_lt_mul_iff_of_pos_right hd).mp (Preorder.lt_of_le_of_lt h₁ h₂)

private theorem Converges.inv {f : Nat → K} {a : K} (hf : Converges f a) (ha : 0 < a) :
    Converges (fun n => (f n)⁻¹) a⁻¹ := by
  have hh : 0 < a/2 := by grind
  apply converges_of_bound (mul_pos hh ha) hf
  apply ev_map (hf _ hh)
  intro n hn
  have := mag_bounds (f n-a)
  have hn' : 0 < f n := by grind
  have hm := mul_le_mul_of_nonneg_right (show a/2 ≤ f n by grind) (Preorder.le_of_lt ha)
  have hc := mul_le_mul_of_nonneg_left hm (mag_nonneg ((f n)⁻¹-a⁻¹))
  have he : ((f n)⁻¹-a⁻¹)*(f n*a) = a-f n := by
    have := Field.inv_mul_cancel (Preorder.ne_of_gt hn')
    have := Field.inv_mul_cancel (Preorder.ne_of_gt ha)
    grind
  have he' := congrArg magnitude he
  rw [mag_mul, mag_of_nonneg (Preorder.le_of_lt (mul_pos hn' ha)), mag_diff a] at he'
  exact he' ▸ hc

private theorem inv_pump_limit (arch : Archimedean K) {q : K} (hq : 1 < q) :
    Converges (fun n => (q^(2*n))⁻¹) 0 := by
  intro ε hε
  apply ev_map (eventually_power_gt arch hq 2 (by decide) ε⁻¹)
  intro n hn
  have hi := inv_pos_iff.mpr hε
  have ht : 0 < q^(2*n) := by grind
  have prod := mul_lt_mul_of_pos_left hn hε
  have hh := mul_lt_mul_of_pos_right prod (inv_pos_iff.mpr ht)
  rw [show (q^(2*n))⁻¹ - 0 = (q^(2*n))⁻¹ by grind,
    mag_of_nonneg (Preorder.le_of_lt (inv_pos_iff.mpr ht))]
  have := Field.mul_inv_cancel (Preorder.ne_of_gt ht)
  grind

/-- On the positive sine branch the circle equation controls s even at varying r.
Here u is the positive root of 3/4. -/
private theorem sine_limit {c s : Nat → K} {u : K} (hu : 0 < u) (hu₂ : 4*u^2 = 3)
    (hc : Converges c (1/2))
    (hphase : Eventually fun n => c n^2 + s n^2 = 1 ∧ 0 < s n) : Converges s u := by
  apply converges_of_bound hu (hc.mul hc)
  apply ev_map hphase
  intro n ⟨hp,hs⟩
  have factor : (s n-u)*(s n+u) = (1/2)*(1/2)-c n*c n := by grind
  have bound := mul_le_mul_of_nonneg_left (show u ≤ s n+u by grind) (mag_nonneg (s n-u))
  have he := congrArg magnitude factor
  rw [mag_mul, mag_of_nonneg (show 0 ≤ s n+u by grind), mag_diff ((1/2)*(1/2))] at he
  exact he ▸ bound

/-- Exact finite normalization. Since z is negative, the coefficient of 1/z³
in the signed character coordinates is the negative of the coefficient using |z|. -/
theorem cubic_parameter {t r c s b : K} (ht : 0 < t) (hr : 0 < r) (hs : 0 < s)
    (hy : 2*c = 1 + b/t^3) :
    let z := -s*(t/r + r/t)
    z < 0 ∧ (2*c-1)*magnitude z^3 = b*(s*(r⁻¹ + r*t⁻¹^2))^3 ∧
      (2*c-1)*z^3 = -((2*c-1)*magnitude z^3) := by
  have hp := mul_pos ht (inv_pos_iff.mpr hr)
  have hp' := mul_pos hr (inv_pos_iff.mpr ht)
  have hsum : 0 < t/r+r/t := by rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
  have hz := mul_neg_of_neg_of_pos (show -s < 0 by grind) hsum
  dsimp only
  rw [magnitude, ite_eq_left hz]
  refine ⟨hz, ?_, by grind only⟩
  have hbase : -(-s*(t/r+r/t))*t⁻¹ = s*(r⁻¹+r*t⁻¹^2) := by
    have := Field.mul_inv_cancel (Preorder.ne_of_gt ht)
    grind [Field.div_eq_mul_inv]
  rw [← hbase, CommSemiring.mul_pow, hy, Field.div_eq_mul_inv b, Field.inv_pow]
  grind only

omit [DecidableLT K] in
private theorem pump_pos {q : K} (hq : 1 < q) (n : Nat) : 0 < q^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact zero_lt_one
  | succ n ih => rw [Semiring.pow_succ]; exact mul_pos ih (by grind)

/-- With the physical sign of the mixed trace, the signed cusp parameter is −p. -/
theorem physical_cusp_coordinates {q r c s b : K} (n : Nat) (hq : 1 < q)
    (hr : 0 < r) (hs : 0 < s) (hphase : c^2+s^2 = 1)
    (hy : 2*c = 1+b/(q^(2*n))^3) :
    let B := active q r c s n
    let z := (Cells.J.mul B).trace
    let t := q^(2*n)
    let p := b*(s*(r⁻¹+r*t⁻¹^2))^3
    z < 0 ∧ (B.trace-1)*magnitude z^3 = p ∧
      B.trace = Cusp.detuned (-p) z ∧ B.trace = Cusp.detuned p (magnitude z) := by
  have hq₀ : 0 < q := by grind
  obtain ⟨_,_,_,hB,hJB⟩ := character_coordinates (Preorder.ne_of_gt hq₀)
    (Preorder.ne_of_gt hr) hphase n
  obtain ⟨hz, hp, hsign⟩ := cubic_parameter (pump_pos hq (2*n)) hr hs hy
  dsimp only at *
  rw [hB, hJB]
  refine ⟨hz, hp, ?_⟩
  rw [hp] at hsign
  generalize -s*(q^(2*n)/r+r/q^(2*n)) = z at hz hp hsign ⊢
  have hcusp : ∀ (x : K), x ≠ 0 → Cusp.detuned ((2*c-1)*x^3) x = 2*c := by
    intro x hx
    have hx₃ : x^3 ≠ 0 := fun h => hx (Field.of_pow_eq_zero x _ h)
    rw [Cusp.detuned, Field.div_eq_mul_inv, Semiring.mul_assoc, Field.mul_inv_cancel hx₃]
    grind
  constructor
  · rw [← hsign]
    exact (hcusp z (Preorder.ne_of_lt hz)).symm
  · have hm : magnitude z ≠ 0 := by rw [magnitude, ite_eq_left hz]; grind
    rw [← hp]
    exact (hcusp (magnitude z) hm).symm

omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
/-- The discriminants use the same values at the positive argument of the cusp limits. -/
theorem cusp_magnitude (y z : K) :
    Cusp.Q y z = Cusp.Q y (magnitude z) ∧ Cusp.T y z = Cusp.T y (magnitude z) := by
  unfold magnitude
  split
  · simp only [Cusp.T, Cusp.Q, Cusp.amplitude]
    constructor <;> grind only
  · exact ⟨rfl, rfl⟩

private theorem eventually_pos {f : Nat → K} {a : K} (h : Converges f a) (ha : 0 < a) :
    Eventually fun n => 0 < f n := by
  apply ev_map (h a ha)
  intro n hn
  have := mag_bounds (f n-a)
  grind

/-- Every fixed b admits positive-sine oscillator phases at all sufficiently large
pump depths over fields with nonnegative square roots, in particular over the reals. -/
theorem phases_exist (arch : Archimedean K) (roots : HasSquareRoots K) {q : K}
    (hq : 1 < q) (b : K) : Eventually fun n =>
    ∃ c s : K, 2*c = 1+b/(q^(2*n))^3 ∧ c^2+s^2 = 1 ∧ 0 < s := by
  have hi := inv_pump_limit arch hq
  have hb := (converges_const b).mul hi.cube
  apply ev_map (hb (1/2) (by grind))
  intro n hn
  let c := (1+b/(q^(2*n))^3)/2
  have hc : 2*c = 1+b/(q^(2*n))^3 := by dsimp [c]; grind
  have bound := mag_bounds (b*((q^(2*n))⁻¹)^3-b*0^3)
  have h₁ : 0 < 1-c ∧ 0 < 1+c := by
    rw [Field.div_eq_mul_inv, Field.inv_pow] at hc
    grind
  have hpos : 0 < 1-c^2 := by have := mul_pos h₁.1 h₁.2; grind
  obtain ⟨s,hs,hsq⟩ := roots (1-c^2) (Preorder.le_of_lt hpos)
  exact ⟨c, s, hc, by grind, by grind⟩

/-- The input coefficient may itself vary. This permits a Taylor remainder in a
physical frequency experiment. Every convergence here quantifies over all ε > 0. -/
theorem physical_scaling_of_scaled_trace (arch : Archimedean K) {q r₀ root b : K}
    (hq : 1 < q) (hr₀ : 0 < r₀) (hroot : 0 < root) (hsq : root^2 = 3)
    {r c s β : Nat → K} (hr : Converges r r₀) (hβ : Converges β b)
    (hphase : Eventually fun n => c n^2 + s n^2 = 1 ∧ 0 < s n)
    (hy : Eventually fun n => 2*c n = 1 + β n/(q^(2*n))^3) :
    Converges (fun n =>
      let B := active q (r n) (c n) (s n) n
      (B.trace-1)*magnitude (Cells.J.mul B).trace^3) (b*(root/(2*r₀))^3) := by
  have hi := inv_pump_limit arch hq
  have hi₃ := hi.cube
  have hc₀ := ((converges_const (1 : K)).add (hβ.mul hi₃)).mul (converges_const (1/2 : K))
  have hc : Converges c (1/2) := by
    apply (show Converges _ (1/2 : K) from
      (show ((1+b*0^3)*(1/2) : K) = 1/2 by grind) ▸ hc₀).replace
    apply ev_map hy
    intro n he
    rw [Field.div_eq_mul_inv, Field.inv_pow] at he
    grind
  have hs := sine_limit (u := root/2) (by grind) (by grind) hc hphase
  have hi₂ := hi.mul hi
  have hm := hs.mul ((hr.inv hr₀).add (hr.mul hi₂))
  have hlim := hβ.mul hm.cube
  have he : b*((root/2)*(r₀⁻¹+r₀*((0 : K)*0)))^3 = b*(root/(2*r₀))^3 := by
    simp only [Field.div_eq_mul_inv, Field.inv_mul]
    grind only
  apply (he ▸ hlim).replace
  apply ev_map (ev_zip (ev_zip hphase hy) (eventually_pos hr hr₀))
  intro n ⟨⟨⟨hd,hsn⟩,hyn⟩,hrn⟩
  have ht := pump_pos hq (2*n)
  have coords := character_coordinates (q := q) (by grind) (Preorder.ne_of_gt hrn) hd n
  obtain ⟨_,_,_,hy',hz'⟩ := coords
  dsimp only at hy' hz' ⊢
  rw [hy', hz']
  simpa only [Semiring.pow_two] using (cubic_parameter ht hrn hsn hyn).2.1.symm

/-- The exact trace prescription y = 1+b/t³ on either sign of b. Fixed r is the
specialization of hr to converges_const r₀. -/
theorem physical_scaling (arch : Archimedean K) {q r₀ root : K} (b : K)
    (hq : 1 < q) (hr₀ : 0 < r₀) (hroot : 0 < root) (hsq : root^2 = 3)
    {r c s : Nat → K} (hr : Converges r r₀)
    (hphase : Eventually fun n => c n^2 + s n^2 = 1 ∧ 0 < s n)
    (hy : Eventually fun n => 2*c n = 1 + b/(q^(2*n))^3) :
    Converges (fun n =>
      let B := active q (r n) (c n) (s n) n
      (B.trace-1)*magnitude (Cells.J.mul B).trace^3) (b*(root/(2*r₀))^3) :=
  physical_scaling_of_scaled_trace arch hq hr₀ hroot hsq hr (converges_const b) hphase hy

/-- At fixed dwell Δ = π/2 take δ = D/t³. In the real oscillator, c and s are the
cosine and sine of π/3 + Δδ modulo full turns. The divided difference of twice
cosine at π/3 extends at zero to its derivative −√3. This elementary trigonometric
fact supplies the slope hypothesis below, including D = 0. The normalized frequency
is (ωR + δ)/ωJ. Lean checks the resulting limit for the actual matrix traces. -/
theorem frequency_detuning_limit (arch : Archimedean K) {q r₀ root ωJ : K} (Δ D : K)
    (hq : 1 < q) (hr₀ : 0 < r₀) (hroot : 0 < root) (hsq : root^2 = 3)
    (_hJ : 0 < ωJ) {c s slope : Nat → K} (hslope : Converges slope (-root))
    (hphase : Eventually fun n => c n^2 + s n^2 = 1 ∧ 0 < s n)
    (hcos : Eventually fun n => 2*c n = 1 + Δ*(D/(q^(2*n))^3)*slope n) :
    Converges (fun n =>
      let δ := D/(q^(2*n))^3
      let B := active q (r₀ + δ/ωJ) (c n) (s n) n
      (B.trace-1)*magnitude (Cells.J.mul B).trace^3) (-(9*Δ*D)/(8*r₀^3)) := by
  have hi := inv_pump_limit arch hq
  have hr := (converges_const r₀).add (((converges_const D).mul hi.cube).mul (converges_const ωJ⁻¹))
  have hratio : Converges (fun n : Nat => r₀ + (D/(q^(2*n))^3)/ωJ) r₀ := by
    simpa only [Field.div_eq_mul_inv, Field.inv_pow, show (0 : K)^3 = 0 by grind,
      Semiring.mul_zero, Semiring.zero_mul, Semiring.add_zero] using hr
  have hβ := (converges_const (Δ*D)).mul hslope
  have hy := ev_map hcos fun n he => (show 2*c n = 1+(Δ*D*slope n)/(q^(2*n))^3 by
    grind [Field.div_eq_mul_inv])
  have h := physical_scaling_of_scaled_trace arch hq hr₀ hroot hsq hratio hβ hphase hy
  have root4 : root^4 = 9 := by
    calc
      _ = (root^2)^2 := by grind only
      _ = 9 := by rw [hsq]; grind
  have coeff : Δ*D*(-root)*(root/(2*r₀))^3 = -(9*Δ*D)/(8*r₀^3) := by
    simp only [Field.div_eq_mul_inv, Field.inv_pow, Field.inv_mul]
    grind
  exact coeff ▸ h

end Scaling

end RollThree.Detuned
