import LeanProofs.Research.RollSpectrum.Proof

namespace RollThree

open RollSpectrum Lean.Grind Std
open Cells (Mat J)
open WeakCells (V)
open GuardCells (guardedRealize guardedStride)

attribute [local instance] Semiring.natCast

/-- Chronological order, with true denoting the active macro. -/
def quietBits : List Bool :=
  [false, false, false, true, false, true, false, false,
   true, false, false, false, true, true, true, false,
   true, false, true, true, false, true, true, true]

def growingBits : List Bool :=
  [false, true, false, true, false, false, true, true,
   false, false, false, false, true, false, true, false,
   true, true, false, false, true, true, true, true]

def quietCells (k n : Nat) := guardedRealize k n quietBits
def growingCells (k n : Nat) := guardedRealize k n growingBits

theorem physical_lengths (k n : Nat) :
    (quietCells k n).length = 24 * guardedStride k n ∧
    (growingCells k n).length = 24 * guardedStride k n :=
  ⟨GuardCells.guardedRealize_length .., GuardCells.guardedRealize_length ..⟩

section Algebra

variable {K : Type u} [Field K]

private theorem macro_product (q r s : K) (k n : Nat) (w : List Bool) :
    WeakCells.transfer q r s (guardedRealize k n w) =
      Cells.monodromy (WeakCells.transferMacro q r s n) w :=
  (GuardCells.monodromy_guardedRealize _ Cells.J_pow_four k n w).trans
    (WeakCells.transfer_realize q r s n w)

private theorem cancelJJ (A : Mat K) : (A.mul J).mul J = A.neg := by
  rw [Mat.mul_assoc, Cells.J_sq, Mat.mul_neg, Mat.mul_one]

private theorem cancelVVV {B : Mat K} (h : B.pow 3 = Mat.one.neg) (A : Mat K) :
    ((A.mul B).mul B).mul B = A.neg := by
  rw [Mat.mul_assoc, Mat.mul_assoc]
  simpa only [Mat.pow_one, Mat.pow_succ, Mat.pow_zero, Mat.mul_one, Mat.mul_neg]
    using congrArg A.mul h

private theorem reduce_words (q r s : K) (n : Nat)
    (cube : (V q r s n).pow 3 = Mat.one.neg) :
    let f := WeakCells.transferMacro q r s n
    let B := V q r s n
    Cells.monodromy f quietBits = Mat.one ∧
    Cells.monodromy f growingBits =
      ((((((J.mul B).mul J).mul B).mul J).mul B).mul J).neg := by
  have cube' := cube
  simp only [Mat.pow_succ, Mat.pow_zero, Mat.mul_one, ← Mat.mul_assoc] at cube'
  simp [quietBits, growingBits, Cells.monodromy_cons, WeakCells.transferMacro,
    cancelJJ, cancelVVV cube, cube', Cells.J_sq]

variable [IsCharP K 0]

theorem quiet_product {q r s : K} (hq : q ≠ 0) (hr : r ≠ 0) (hs : s*s = 3) (k n : Nat) :
    WeakCells.transfer q r s (quietCells k n) = Mat.one := by
  rw [quietCells, macro_product]
  exact (reduce_words q r s n (WeakCells.V_cube hq hr hs n)).1

private theorem core_trace {B : Mat K} (ha : B.a = 1/2) (hd : B.d = 1/2)
    (hdet : B.det = 1) :
    ((((((J.mul B).mul J).mul B).mul J).mul B).mul J).neg.trace =
      (B.b - B.c)^2 - 1 := by
  simp only [Mat.neg, J, Mat.trace, Mat.mul, Mat.det, ha, hd] at *
  grind

theorem growing_det {q r s : K} (hq : q ≠ 0) (hr : r ≠ 0) (hs : s*s = 3) (k n : Nat) :
    (WeakCells.transfer q r s (growingCells k n)).det = 1 := by
  have hj : (J : Mat K).det = 1 := by simp only [J, Mat.det]; grind
  rw [growingCells, macro_product, (reduce_words q r s n (WeakCells.V_cube hq hr hs n)).2]
  simp only [Mat.det_neg, Mat.det_mul, hj, WeakCells.V_det hq hr hs, Semiring.one_mul]

theorem growing_trace {q r s : K} (hq : q ≠ 0) (hr : r ≠ 0) (hs : s*s = 3) (k n : Nat) :
    (WeakCells.transfer q r s (growingCells k n)).trace =
      ((s / (2*r)) * q^(2*n) + (s*r/2) / q^(2*n))^2 - 1 := by
  rw [growingCells, macro_product, (reduce_words q r s n (WeakCells.V_cube hq hr hs n)).2,
    core_trace (by rw [WeakCells.V_entries q r s n hq]) (by rw [WeakCells.V_entries q r s n hq])
      (WeakCells.V_det hq hr hs n), WeakCells.V_entries q r s n hq]
  congr 2
  grind [Field.inv_mul, Field.div_eq_mul_inv]

end Algebra

section Ordered

variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

open OrderedRing Field.IsOrdered

theorem growing_trace_polynomial {q r s : K} (hq : q ≠ 0) (hr : r ≠ 0)
    (hs : s*s = 3) (k n : Nat) :
    (WeakCells.transfer q r s (growingCells k n)).trace =
      (WeakThreshold.traceMagnitude q r s n)^2 - 1 :=
  growing_trace hq hr hs k n

/-- The expanding multiplier is positive and works on every repetition of the
    actual cell list. The gain bound holds even at n = 0 and for every guard. -/
theorem growing_mode (sqrt : WeakThreshold.HasSquareRoots K) {s : K} (hs : s*s = 3)
    (h k n : Nat) :
    let q : K := WeakCells.q h
    let M := periodMap h s (growingCells k n)
    ∃ gain : K, 1 < gain ∧ gain + gain⁻¹ = M.trace ∧
      q^(4*n) / 4 ≤ gain ∧ ∃ v : K × K, v ≠ (0,0) ∧ ∀ j : Nat,
        (periodMap h s (List.replicate j (growingCells k n)).flatten).act v =
          Mat.scale (gain^j) v := by
  let q : K := WeakCells.q h
  let r : K := WeakCells.r h
  let M := periodMap h s (growingCells k n)
  obtain ⟨hr, hr1, hq⟩ := WeakCells.ratio_order (K := K) h
  have hrpos : 0 < r := hr
  have hrlt : r < 1 := hr1
  have hqgt : 1 < q := hq
  have hq0 : q ≠ 0 := by grind
  have hr0 := Preorder.ne_of_gt hrpos
  let t := q^(2*n)
  have ht : 1 ≤ t := by
    simpa only [Semiring.pow_zero] using
      (Cells.scalar_pow_mono_exponent (Preorder.le_of_lt hqgt) (Nat.zero_le (2*n)))
  have ht0 : t ≠ 0 := by grind
  let x := t / r
  let y := r / t
  have hxy : x*y = 1 := by dsimp [x,y]; grind [Field.div_eq_mul_inv]
  have hx : 1 < x := by
    dsimp only [x]
    rw [Field.div_eq_mul_inv]
    apply (lt_mul_inv_iff_mul_lt _ _ hrpos).mpr
    grind
  have htx : t ≤ x := by
    dsimp only [x]
    rw [Field.div_eq_mul_inv]
    apply (le_mul_inv_iff_mul_le _ _ hrpos).mpr
    have := mul_le_mul_of_nonneg_left (Preorder.le_of_lt hrlt) (show 0 ≤ t by grind)
    grind
  have hy : y < 1 := by
    dsimp only [y]
    rw [Field.div_eq_mul_inv]
    apply (mul_inv_lt_iff_lt_mul _ _ (show 0 < t by grind)).mpr
    grind
  have htr : M.trace = (3/4)*(x+y)^2 - 1 := by
    rw [show M.trace = (WeakThreshold.traceMagnitude q r s n)^2 - 1 from
      growing_trace_polynomial hq0 hr0 hs k n, WeakThreshold.traceMagnitude_sq n hs]
  have hgap := mul_pos (show 0 < x-y by grind) (show 0 < x-y by grind)
  have hhyper : 2 < M.trace := by grind
  obtain ⟨gain, hg, hroot⟩ := WeakThreshold.exists_expanding_root sqrt hhyper
  have hginv := Field.mul_inv_cancel (show gain ≠ 0 by grind)
  have hi : gain⁻¹ ≤ 1 := by
    have := (mul_inv_lt_iff_lt_mul 1 1 (show 0 < gain by grind)).mpr (show 1 < 1*gain by grind)
    grind
  have hd : M.det = 1 := growing_det hq0 hr0 hs k n
  obtain ⟨v, hv, he⟩ := Damping.has_mode (M := M) (e := gain) (by grind)
  have htx2 := Cells.scalar_pow_le_pow (show 0 ≤ t by grind) htx 2
  have ht2 := Cells.scalar_pow_le_pow (show (0 : K) ≤ 1 by grind) ht 2
  have hy2 := sq_nonneg (a := y)
  have hpow : q^(4*n) = t^2 := by
    rw [show 4*n = (2*n)*2 by omega, Cells.scalar_pow_mul]
  refine ⟨gain, hg, hroot, ?_, v, hv, fun j => ?_⟩
  · change q^(4*n) / 4 ≤ gain
    rw [hpow]
    grind
  · unfold periodMap WeakCells.transfer
    rw [Cells.monodromy_repeat]
    exact Mat.act_pow_of_eigen he j

/-- For every prescribed contrast one physical parameter and one threshold work
    for all guard sizes. For k < n the second bound counts elapsed physical cells. -/
theorem weak_contrast_rate (arch : WeakThreshold.Archimedean K)
    (sqrt : WeakThreshold.HasSquareRoots K) (ε : K) (hε : 0 < ε) :
    ∃ (h : Nat) (s : K), 0 < s ∧ s*s = 3 ∧
      WeakCells.stiffness (K := K) h .c / WeakCells.stiffness h .r ≤ 1 + ε ∧
      ∃ N : Nat, ∀ n ≥ N, ∀ k : Nat,
        periodMap h s (quietCells k n) = Mat.one ∧
        ∃ gain : K, 1 < gain ∧ (WeakCells.q h : K)^(3*n) ≤ gain ∧
          (k < n → ∀ j : Nat, (WeakCells.q h : K)^((growingCells k n).length*j) ≤
            gain^(64*j)) ∧
          ∃ v : K × K, v ≠ (0,0) ∧ ∀ j : Nat,
            (periodMap h s (List.replicate j (growingCells k n)).flatten).act v =
              Mat.scale (gain^j) v := by
  obtain ⟨h, hh⟩ := WeakCells.exists_weak_contrast
    (fun x => (arch x).imp (fun _ hx => Preorder.le_of_lt hx)) ε hε
  obtain ⟨s, hs, hs2⟩ := sqrt 3 (by grind)
  have hs' : s*s = 3 := by grind
  obtain ⟨hr, _, hq⟩ := WeakCells.ratio_order (K := K) h
  let q : K := WeakCells.q h
  obtain ⟨N, hN⟩ := WeakThreshold.eventually_power_gt arch hq 1 (by decide) 4
  refine ⟨h, s, by grind, hs', hh h (Nat.le_refl h), N, fun n hn k => ?_⟩
  obtain ⟨gain, hg, _, hbound, hmode⟩ := growing_mode sqrt hs' h k n
  have h4 : 4 < q^n := by simpa only [Nat.one_mul] using hN n hn
  have hpow : q^(4*n) = q^(3*n) * q^n := by
    rw [← Semiring.pow_add, show 3*n + n = 4*n by omega]
  have hpos := Cells.scalar_pow_nonneg (show 0 ≤ q by change 0 ≤ (WeakCells.q h : K); grind) (3*n)
  have hprod := mul_le_mul_of_nonneg_left (Preorder.le_of_lt h4) hpos
  change q^(4*n) / 4 ≤ gain at hbound
  rw [hpow] at hbound
  have hlow : q^(3*n) ≤ gain := by grind
  refine ⟨quiet_product (by grind : (WeakCells.q h : K) ≠ 0) (Preorder.ne_of_gt hr) hs' k n,
    gain, hg, hlow, ?_, hmode⟩
  intro hkn j
  apply Cells.growth_by_elapsed_cells (Preorder.le_of_lt hq) hlow _ j
  rw [(physical_lengths k n).2, guardedStride]
  omega

end Ordered
end RollThree
