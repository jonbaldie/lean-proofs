import LeanProofs.Research.RollSpectrum.Floquet

namespace RollSpectrum.WeakCells

open Lean.Grind Std
open Cells (Cell Mat J)

attribute [local instance] Semiring.natCast

def phaseResidue : Cell → Nat
  | .j => 3
  | .c => 9
  | .r => 2

/-- With duration π/2, this counts the phase in twelfths of a full turn. -/
def phaseTwelfths (h : Nat) (cell : Cell) : Nat := 12 * h + phaseResidue cell

theorem phaseTwelfths_mod (h : Nat) (cell : Cell) :
    phaseTwelfths h cell % 12 = phaseResidue cell := by
  cases cell <;> simp only [phaseTwelfths, phaseResidue] <;> omega

section Field

variable {K : Type u} [Field K] [IsCharP K 0]

def frequency (h : Nat) (cell : Cell) : K := (phaseTwelfths h cell : K) / 3

def stiffness (h : Nat) (cell : Cell) : K := (frequency h cell : K) ^ 2

omit [IsCharP K 0] in
private theorem stiffness_div (h : Nat) (a b : Cell) :
    stiffness (K := K) h a / stiffness h b = (frequency h a / frequency h b) ^ 2 := by
  simp only [stiffness, Field.div_eq_mul_inv, Field.inv_pow, CommSemiring.mul_pow]

def q (h : Nat) : K := 1 + 2 / (4 * (h : K) + 1)

def r (h : Nat) : K := 1 - 1 / (3 * (4 * (h : K) + 1))

theorem frequency_j (h : Nat) : frequency (K := K) h .j = 4 * (h : K) + 1 := by
  simp only [frequency, phaseTwelfths, phaseResidue] <;> grind

theorem frequency_c (h : Nat) : frequency (K := K) h .c = 4 * (h : K) + 3 := by
  simp only [frequency, phaseTwelfths, phaseResidue] <;> grind

theorem frequency_r (h : Nat) : frequency (K := K) h .r = 4 * (h : K) + 2 / 3 := by
  simp only [frequency, phaseTwelfths, phaseResidue] <;> grind

theorem frequency_ratios (h : Nat) (hj : (4 * (h : K) + 1) ≠ 0) :
    frequency h .c / frequency h .j = (q h : K) ∧
    frequency h .r / frequency h .j = (r h : K) := by
  rw [frequency_j, frequency_c, frequency_r]
  simp only [q, r]
  constructor <;> grind

omit [IsCharP K 0] in
def C (q : K) : Mat K := ⟨0, -(1 / q), q, 0⟩

omit [IsCharP K 0] in
def R (r s : K) : Mat K := ⟨1 / 2, s / (2 * r), -(r * s) / 2, 1 / 2⟩

omit [IsCharP K 0] in
def cellMatrix (q r s : K) : Cell → Mat K
  | .j => J
  | .c => C q
  | .r => R r s

/-- Coordinates are angle and velocity divided by the J frequency. -/
theorem cellMatrix_eq_oscillatorStep (q r s : K) (cell : Cell) :
    cellMatrix q r s cell =
      Cells.oscillatorStep (match cell with | .j => 1 | .c => q | .r => r)
        (Cells.phaseCos cell) (Cells.phaseSin s cell) := by
  cases cell <;> apply Mat.ext_mat <;>
    simp only [cellMatrix, J, C, R, Cells.oscillatorStep, Cells.phaseCos, Cells.phaseSin] <;>
    grind [Field.div_eq_mul_inv, Field.inv_mul]

omit [IsCharP K 0] in
def D (q : K) : Mat K := ⟨q, 0, 0, 1 / q⟩

omit [IsCharP K 0] in
def Di (q : K) : Mat K := ⟨1 / q, 0, 0, q⟩

omit [IsCharP K 0] in
def V (q r s : K) (n : Nat) : Mat K :=
  ((D q).pow n).mul ((R r s).mul ((Di q).pow n))

omit [IsCharP K 0] in
theorem JC (q : K) : (J : Mat K).mul (C q) = D q := by
  apply Mat.ext_mat <;> simp only [J, C, D, Mat.mul] <;> grind

omit [IsCharP K 0] in
theorem CJ (q : K) : (C q).mul (J : Mat K) = Di q := by
  apply Mat.ext_mat <;> simp only [J, C, Di, Mat.mul] <;> grind

theorem J_order_four :
    (J : Mat K).pow 4 = Mat.one ∧ (J : Mat K).pow 2 ≠ Mat.one := by
  refine ⟨Cells.J_pow_four, ?_⟩
  rw [Mat.pow_succ, Mat.pow_one, Cells.J_sq]
  intro he
  have ha := congrArg Mat.a he
  simp only [Mat.neg, Mat.one] at ha
  grind

omit [IsCharP K 0] in
private theorem diag_pow (a b : K) (n : Nat) :
    (⟨a, 0, 0, b⟩ : Mat K).pow n = ⟨a ^ n, 0, 0, b ^ n⟩ := by
  induction n with
  | zero => simp [Mat.one, Semiring.pow_zero]
  | succ n ih =>
    rw [Mat.pow_succ, ih]
    apply Mat.ext_mat <;> simp only [Mat.mul, Semiring.pow_succ] <;> grind

theorem V_entries (q r s : K) (n : Nat) (hq : q ≠ 0) :
    V q r s n = ⟨1 / 2, s * q ^ (2 * n) / (2 * r),
      -(s * r) / (2 * q ^ (2 * n)), 1 / 2⟩ := by
  have hqn : q ^ n ≠ 0 := fun hz => hq (Field.of_pow_eq_zero q n hz)
  rw [V, D, Di, diag_pow, diag_pow, show (1 / q : K) = q⁻¹ by grind,
    ← Field.inv_pow, show 2 * n = n + n by omega, Semiring.pow_add]
  apply Mat.ext_mat <;> simp only [R, Mat.mul] <;>
    grind [Field.div_eq_mul_inv, Field.inv_mul]

private def active (r s t : K) : Mat K :=
  ⟨1 / 2, s * t / (2 * r), -(s * r) / (2 * t), 1 / 2⟩

private theorem active_det {r s t : K} (hr : r ≠ 0) (ht : t ≠ 0) (hs : s * s = 3) :
    (active r s t).det = 1 := by
  simp only [active, Mat.det]
  grind [Field.div_eq_mul_inv, Field.inv_mul]

private theorem active_sq {r s t : K} (hr : r ≠ 0) (ht : t ≠ 0) (hs : s * s = 3) :
    (active r s t).pow 2 =
      ⟨-(1 / 2), (active r s t).b, (active r s t).c, -(1 / 2)⟩ := by
  rw [Mat.pow_succ, Mat.pow_one]
  apply Mat.ext_mat <;> simp only [active, Mat.mul] <;>
    grind [Field.div_eq_mul_inv, Field.inv_mul]

private theorem active_cube {r s t : K} (hr : r ≠ 0) (ht : t ≠ 0) (hs : s * s = 3) :
    (active r s t).pow 3 = (Mat.one : Mat K).neg := by
  rw [Mat.pow_succ, active_sq hr ht hs]
  apply Mat.ext_mat <;> simp only [active, Mat.mul, Mat.one, Mat.neg] <;>
    grind [Field.div_eq_mul_inv, Field.inv_mul]

theorem V_det {q r s : K} (hq : q ≠ 0) (hr : r ≠ 0) (hs : s * s = 3) (n : Nat) :
    (V q r s n).det = 1 := by
  rw [V_entries q r s n hq]
  exact active_det hr (fun hz => hq (Field.of_pow_eq_zero q _ hz)) hs

theorem V_cube {q r s : K} (hq : q ≠ 0) (hr : r ≠ 0) (hs : s * s = 3) (n : Nat) :
    (V q r s n).pow 3 = (Mat.one : Mat K).neg := by
  rw [V_entries q r s n hq]
  exact active_cube hr (fun hz => hq (Field.of_pow_eq_zero q _ hz)) hs

omit [IsCharP K 0] in
def transfer (q r s : K) (word : List Cell) : Mat K :=
  Cells.monodromy (cellMatrix q r s) word

omit [IsCharP K 0] in
def transferMacro (q r s : K) (n : Nat) : Bool → Mat K
  | false => J
  | true => V q r s n

omit [IsCharP K 0] in
theorem transfer_macroWord (q r s : K) (n : Nat) (b : Bool) :
    transfer q r s (Cells.macroWord n b) = transferMacro q r s n b := by
  cases b with
  | false =>
    rw [transfer, Cells.macroWord, transferMacro, Cells.monodromy_replicate, cellMatrix,
      Mat.pow_succ, Mat.pow_mul, Cells.J_pow_four, Mat.one_pow, Mat.mul_one]
  | true =>
    simp only [transfer, Cells.macroWord, transferMacro, Cells.monodromy_append,
      Cells.monodromy_repeat, Cells.monodromy_cons, Cells.monodromy_nil, Mat.one_mul,
      cellMatrix, JC, CJ, V]

omit [IsCharP K 0] in
theorem transfer_realize (q r s : K) (n : Nat) (word : List Bool) :
    transfer q r s (Cells.realize n word) = Cells.monodromy (transferMacro q r s n) word := by
  induction word with
  | nil => rfl
  | cons b word ih =>
    change Cells.monodromy (cellMatrix q r s) (Cells.macroWord n b ++ Cells.realize n word) = _
    rw [Cells.monodromy_append, Cells.monodromy_cons, ← transfer, ← transfer, ih, transfer_macroWord]

def stableWord : List Bool := [false, false, true, false, false, true, true, true]

def unstableWord : List Bool := [false, false, false, true, true, false, true, true]

theorem period_lengths (n : Nat) :
    (Cells.realize n stableWord).length = 8 * (4 * n + 1) ∧
      (Cells.realize n unstableWord).length = 8 * (4 * n + 1) := by
  simp [stableWord, unstableWord]

theorem stable_transfer {q r s : K} (hq : q ≠ 0) (hr : r ≠ 0) (hs : s * s = 3)
    (n : Nat) : transfer q r s (Cells.realize n stableWord) = (V q r s n).neg := by
  rw [transfer_realize]
  have cancel (A : Mat K) : (A.mul J).mul J = A.neg := by
    rw [Mat.mul_assoc, Cells.J_sq, Mat.mul_neg, Mat.mul_one]
  have hv := V_cube hq hr hs n
  simp only [Mat.pow_succ, Mat.pow_zero, Mat.mul_one, ← Mat.mul_assoc] at hv
  simp [stableWord, Cells.monodromy_cons, transferMacro, hv, Cells.J_sq, cancel]

omit [IsCharP K 0] in
theorem unstable_transfer (q r s : K) (n : Nat) :
    transfer q r s (Cells.realize n unstableWord) =
      (((V q r s n).pow 2).mul J |>.pow 2).neg := by
  rw [transfer_realize]
  simp [unstableWord, Cells.monodromy_cons, transferMacro, Mat.pow_succ, Mat.mul_assoc, Cells.J_sq]

theorem stable_trace {q r s : K} (hq : q ≠ 0) (hr : r ≠ 0) (hs : s * s = 3) (n : Nat) :
    (transfer q r s (Cells.realize n stableWord)).trace = -1 := by
  rw [stable_transfer hq hr hs, Mat.trace_neg, V_entries q r s n hq]
  simp only [Mat.trace]
  grind

theorem stable_cube {q r s : K} (hq : q ≠ 0) (hr : r ≠ 0) (hs : s * s = 3) (n : Nat) :
    (transfer q r s (Cells.realize n stableWord)).pow 3 = Mat.one := by
  rw [stable_transfer hq hr hs]
  have hv := V_cube hq hr hs n
  simp only [Mat.pow_succ, Mat.pow_zero, Mat.mul_one, Mat.mul_neg, Mat.neg_mul, Mat.neg_neg] at hv ⊢
  rw [hv, Mat.neg_neg]

theorem stable_repeated {q r s : K} (hq : q ≠ 0) (hr : r ≠ 0) (hs : s * s = 3)
    (n cycles : Nat) :
    let word := Cells.realize n stableWord
    transfer q r s (List.replicate cycles word).flatten =
      transfer q r s (List.replicate (cycles % 3) word).flatten := by
  simp only [transfer, Cells.monodromy_repeat]
  exact Cells.pow_mod_of_pow_eq_one (stable_cube hq hr hs n) cycles

omit [IsCharP K 0] in
private theorem J_det : (J : Mat K).det = 1 := by
  simp only [J, Mat.det]
  grind

theorem unstable_det {q r s : K} (hq : q ≠ 0) (hr : r ≠ 0) (hs : s * s = 3) (n : Nat) :
    (transfer q r s (Cells.realize n unstableWord)).det = 1 := by
  rw [unstable_transfer, Mat.det_neg]
  apply Mat.det_pow_of_det_one
  rw [Mat.det_mul, Mat.det_pow_of_det_one (V_det hq hr hs n), J_det, Semiring.one_mul]

theorem unstable_trace {q r s : K} (hq : q ≠ 0) (hr : r ≠ 0) (hs : s * s = 3)
    (n : Nat) :
    let t := q ^ (2 * n)
    (transfer q r s (Cells.realize n unstableWord)).trace =
      2 - (3 / 4) * (t / r + r / t) ^ 2 := by
  dsimp
  let t := q ^ (2 * n)
  have ht : t ≠ 0 := fun hz => hq (Field.of_pow_eq_zero q _ hz)
  have ha : V q r s n = active r s t := V_entries q r s n hq
  have hd : (((V q r s n).pow 2).mul J).det = 1 := by
    rw [Mat.det_mul, Mat.det_pow_of_det_one (V_det hq hr hs n), J_det, Semiring.one_mul]
  have htr : (((V q r s n).pow 2).mul J).trace = -(s / 2) * (t / r + r / t) := by
    rw [ha, active_sq hr ht hs]
    simp only [active, J, Mat.trace, Mat.mul]
    grind [Field.div_eq_mul_inv, Field.inv_mul]
  rw [unstable_transfer, Mat.trace_neg, Mat.pow_succ, Mat.pow_one, Mat.trace_mul_self, hd, htr]
  change -((-(s / 2) * (t / r + r / t)) * (-(s / 2) * (t / r + r / t)) - 2 * 1) = _
  grind

end Field

section Ordered

variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K]

open Field.IsOrdered OrderedRing

private theorem div_le_iff {a b c : K} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  calc
    a / b ≤ c ↔ a / b * b ≤ c * b := (mul_le_mul_iff_of_pos_right hb).symm
    _ ↔ _ := by rw [Field.div_mul_cancel (Preorder.ne_of_gt hb)]

private theorem frequency_j_pos (h : Nat) : 0 < frequency (K := K) h .j := by
  rw [frequency_j]
  have : 0 ≤ (h : K) := natCast_nonneg
  grind

theorem frequency_order (h : Nat) :
    0 < frequency (K := K) h .r ∧ frequency (K := K) h .r < frequency h .j ∧
      frequency (K := K) h .j < frequency h .c := by
  rw [frequency_r, frequency_j, frequency_c]
  have : 0 ≤ (h : K) := natCast_nonneg
  grind

theorem ratio_order (h : Nat) : 0 < (r h : K) ∧ r h < (1 : K) ∧ (1 : K) < q h := by
  have hj := frequency_j_pos (K := K) h
  obtain ⟨hr, hrj, hjc⟩ := frequency_order (K := K) h
  obtain ⟨hq', hr'⟩ := frequency_ratios (K := K) h (frequency_j (K := K) h ▸ Preorder.ne_of_gt hj)
  rw [← hq', ← hr', Field.div_eq_mul_inv, Field.div_eq_mul_inv]
  have hi := inv_pos_iff.mpr hj
  constructor
  · exact mul_pos hr hi
  rw [← Field.mul_inv_cancel (Preorder.ne_of_gt hj)]
  exact ⟨mul_lt_mul_of_pos_right hrj hi, mul_lt_mul_of_pos_right hjc hi⟩

theorem cellMatrix_physical (h : Nat) (s : K) (cell : Cell) :
    cellMatrix (q h) (r h) s cell =
      Cells.oscillatorStep (frequency h cell / frequency h .j)
        (Cells.phaseCos cell) (Cells.phaseSin s cell) := by
  have hj := frequency_j_pos (K := K) h
  obtain ⟨hq', hr'⟩ := frequency_ratios (K := K) h (frequency_j (K := K) h ▸ Preorder.ne_of_gt hj)
  rw [cellMatrix_eq_oscillatorStep]
  cases cell
  · have h : frequency h .j / frequency h .j = (1 : K) := by grind
    simp only [h]
  · rw [hq']
  · rw [hr']

theorem stiffness_ratios (h : Nat) :
    stiffness (K := K) h .c / stiffness h .j = (q h : K) ^ 2 ∧
      stiffness (K := K) h .r / stiffness h .j = (r h : K) ^ 2 := by
  have hj := frequency_j_pos (K := K) h
  obtain ⟨hq', hr'⟩ := frequency_ratios (K := K) h (frequency_j (K := K) h ▸ Preorder.ne_of_gt hj)
  exact ⟨by rw [stiffness_div, hq'], by rw [stiffness_div, hr']⟩

theorem stiffness_bounds (h : Nat) (cell : Cell) :
    0 < stiffness (K := K) h .r ∧ stiffness (K := K) h .r ≤ stiffness h cell ∧
      stiffness (K := K) h cell ≤ stiffness h .c := by
  obtain ⟨hr, hrj, hjc⟩ := frequency_order (K := K) h
  have hj := frequency_j_pos (K := K) h
  have sq_mono {a b : K} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
    have hb : 0 ≤ b := by grind
    have h₁ := mul_le_mul_of_nonneg_left hab ha
    have h₂ := mul_le_mul_of_nonneg_right hab hb
    grind
  have hr2 : 0 < (frequency h .r : K) ^ 2 := by
    have := mul_pos hr hr
    grind
  have h₁ := sq_mono (Preorder.le_of_lt hr) (Preorder.le_of_lt hrj)
  have h₂ := sq_mono (Preorder.le_of_lt hj) (Preorder.le_of_lt hjc)
  cases cell <;> simp only [stiffness] <;> grind

theorem stiffness_ratio (h : Nat) :
    stiffness (K := K) h .c / stiffness h .r = (q h : K) ^ 2 / (r h : K) ^ 2 := by
  have hj := frequency_j_pos (K := K) h
  obtain ⟨hr, _, _⟩ := frequency_order (K := K) h
  obtain ⟨hq', hr'⟩ := frequency_ratios (K := K) h (frequency_j (K := K) h ▸ Preorder.ne_of_gt hj)
  have hj0 := Preorder.ne_of_gt hj
  have hr0 := Preorder.ne_of_gt hr
  rw [← hq', ← hr', stiffness, stiffness]
  simp only [Field.div_eq_mul_inv, Field.inv_mul, Field.inv_inv, Field.inv_pow]
  grind

theorem stiffness_contrast_bound (h : Nat) :
    stiffness (K := K) h .c / stiffness h .r ≤ 1 + 40 / (12 * (h : K) + 2) := by
  let d : K := 12 * (h : K) + 2
  have hh : 0 ≤ (h : K) := natCast_nonneg
  have hd₂ : (2 : K) ≤ d := by dsimp [d]; grind
  have hd : 0 < d := by grind
  have hi : 0 < d⁻¹ := inv_pos_iff.mpr hd
  have hib : d⁻¹ ≤ (1 / 2 : K) := by
    have hle : (1 : K) / d ≤ 1 / 2 := (div_le_iff hd).mpr (by grind)
    simpa only [Field.div_eq_mul_inv, Semiring.one_mul] using hle
  have hi₂ := mul_le_mul_of_nonneg_right hib (Preorder.le_of_lt hi)
  obtain ⟨hr, _, _⟩ := frequency_order (K := K) h
  have hd0 := Preorder.ne_of_gt hd
  have hr0 := Preorder.ne_of_gt hr
  have hratio : frequency h .c / frequency h .r = (1 : K) + 7 * d⁻¹ := by
    have he : (3 : K) * frequency h .r = d := by
      rw [frequency_r]
      dsimp [d]
      grind
    have hc : (3 : K) * frequency h .c = d + 7 := by
      rw [frequency_c]
      dsimp [d]
      grind
    grind [Field.div_eq_mul_inv]
  rw [stiffness_div, hratio]
  change (1 + 7 * d⁻¹) ^ 2 ≤ 1 + 40 / d
  rw [Field.div_eq_mul_inv]
  grind

/-- Every h above this threshold meets the prescribed relative stiffness contrast. -/
theorem weak_contrast_of_large (ε : K) (h : Nat)
    (hε : 0 < ε) (hh : 40 / ε ≤ (h : K)) :
    stiffness (K := K) h .c / stiffness h .r ≤ 1 + ε := by
  let d : K := 12 * (h : K) + 2
  have hh0 : 0 ≤ (h : K) := natCast_nonneg
  have hd : 0 < d := by dsimp [d]; grind
  have hh' : (40 : K) ≤ (h : K) * ε :=
    (div_le_iff hε).mp hh
  have hhd : (h : K) ≤ d := by dsimp [d]; grind
  have hprod := mul_le_mul_of_nonneg_right hhd (Preorder.le_of_lt hε)
  have he : 40 / d ≤ ε := (div_le_iff hd).mpr (by grind)
  have hb := stiffness_contrast_bound (K := K) h
  change stiffness (K := K) h .c / stiffness h .r ≤ 1 + 40 / d at hb
  grind

/-- Nat cofinality is the Archimedean hypothesis on the scalar field. -/
theorem exists_weak_contrast (natCofinal : ∀ x : K, ∃ h : Nat, x ≤ (h : K))
    (ε : K) (hε : 0 < ε) :
    ∃ h : Nat, ∀ H : Nat, h ≤ H →
      stiffness (K := K) H .c / stiffness H .r ≤ 1 + ε := by
  obtain ⟨h, hh⟩ := natCofinal (40 / ε)
  refine ⟨h, fun H hH => weak_contrast_of_large ε H hε ?_⟩
  have hcast : (h : K) ≤ (H : K) := natCast_le_natCast_of_le h H hH
  grind

private theorem bernoulli (x : K) (hx : 0 ≤ x) (n : Nat) :
    1 + (n : K) * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp only [Semiring.natCast_zero, Semiring.pow_zero]; grind
  | succ n ih =>
    rw [Semiring.natCast_succ, Semiring.pow_succ]
    have hn : 0 ≤ (n : K) := natCast_nonneg
    have h₁ : 0 ≤ (1 + x : K) := by grind
    have h₂ := mul_le_mul_of_nonneg_right ih h₁
    have h₃ := mul_nonneg (mul_nonneg hn hx) hx
    grind

private theorem scale_ge_five (h n : Nat) (hn : 4 * h + 1 ≤ n) :
    (5 : K) ≤ (q h : K) ^ (2 * n) := by
  let b : K := 4 * (h : K) + 1
  have hb : 0 < b := by
    simpa only [frequency_j, b] using frequency_j_pos (K := K) h
  have hx : 0 ≤ 2 / b := by
    rw [Field.div_eq_mul_inv]
    exact mul_nonneg (by grind) (Preorder.le_of_lt (inv_pos_iff.mpr hb))
  have hbn : b ≤ (n : K) := by
    have hh := natCast_le_natCast_of_le (R := K) _ _ hn
    rw [Semiring.natCast_add, Semiring.natCast_mul, Semiring.natCast_one] at hh
    simpa only [b, Semiring.natCast_eq_ofNat (α := K) 4] using hh
  have hmul := mul_le_mul_of_nonneg_right hbn hx
  have hcancel : b * (2 / b) = (2 : K) := by grind
  have ht : 1 + ((2 * n : Nat) : K) * (2 / b) ≤ (q h : K) ^ (2 * n) := bernoulli _ hx _
  rw [Semiring.natCast_mul] at ht
  have htwo : ((2 : Nat) : K) = 2 := Semiring.natCast_eq_ofNat 2
  grind

theorem unstable_trace_bound {s : K} (hs : s * s = 3) (h n : Nat) (hn : 4 * h + 1 ≤ n) :
    2 * (q h : K) ^ (2 * n) ≤ -(transfer (q h) (r h) s (Cells.realize n unstableWord)).trace := by
  obtain ⟨hr, hr₁, hq⟩ := ratio_order (K := K) h
  let t : K := (q h : K) ^ (2 * n)
  have ht : (5 : K) ≤ t := scale_ge_five h n hn
  have ht0 : 0 < t := by grind
  have htr : t ≤ t / (r h : K) := by
    have hprod := mul_le_mul_of_nonneg_left (Preorder.le_of_lt hr₁) (Preorder.le_of_lt ht0)
    rw [Field.div_eq_mul_inv]
    exact (le_mul_inv_iff_mul_le _ _ hr).mpr (by grind)
  have hrt : 0 < (r h : K) / t := by
    rw [Field.div_eq_mul_inv]
    exact mul_pos hr (inv_pos_iff.mpr ht0)
  let u := t / (r h : K) + (r h : K) / t
  have hu : t ≤ u := by dsimp [u]; grind
  have hpoly := mul_nonneg (show 0 ≤ u - 5 by grind) (show 0 ≤ 3 * u + 7 by grind)
  rw [unstable_trace (by grind : (q h : K) ≠ 0) (Preorder.ne_of_gt hr) hs]
  change 2 * t ≤ -(2 - (3 / 4) * u ^ 2)
  grind

theorem unstable_trace_lt {s : K} (hs : s * s = 3) (h n : Nat) (hn : 4 * h + 1 ≤ n) :
    (transfer (q h) (r h) s (Cells.realize n unstableWord)).trace < -2 := by
  have ht : (5 : K) ≤ (q h : K) ^ (2 * n) := scale_ge_five h n hn
  have hb := unstable_trace_bound hs h n hn
  grind

theorem unstable_exponential (roots : Cells.HasNonnegSquareRoots K) {s : K}
    (hs : s * s = 3) (h n : Nat) (hn : 4 * h + 1 ≤ n) :
    let word := Cells.realize n unstableWord
    ∃ μ : K, 1 < μ ∧ (q h : K) ^ (2 * n) ≤ μ ∧
      ∃ v : K × K, v ≠ (0, 0) ∧ ∀ cycles : Nat,
        (transfer (q h) (r h) s (List.replicate cycles word).flatten).act v =
          Mat.scale ((-μ) ^ cycles) v := by
  dsimp only
  obtain ⟨hr, _, hq⟩ := ratio_order (K := K) h
  have ht : (5 : K) ≤ (q h : K) ^ (2 * n) := scale_ge_five h n hn
  have hg : (1 : K) < (q h : K) ^ (2 * n) := by grind
  have hd := unstable_det (by grind : (q h : K) ≠ 0) (Preorder.ne_of_gt hr) hs n
  obtain ⟨μ, hμ, v, hv, he⟩ :=
    Cells.negative_trace_mode roots hd hg (unstable_trace_bound hs h n hn)
  refine ⟨μ, by grind, hμ, v, hv, fun cycles => ?_⟩
  rw [transfer, Cells.monodromy_repeat]
  exact Mat.act_pow_of_eigen he cycles

theorem weak_floquet_of_large {s ε : K} (hs : s * s = 3) (hε : 0 < ε)
    (h n : Nat) (hh : 40 / ε ≤ (h : K)) (hn : 4 * h + 1 ≤ n) :
    let stable := transfer (q h) (r h) s (Cells.realize n stableWord)
    let unstable := transfer (q h) (r h) s (Cells.realize n unstableWord)
    stiffness (K := K) h .c / stiffness h .r ≤ 1 + ε ∧
      stable.pow 3 = Mat.one ∧ unstable.det = 1 ∧ unstable.trace < -2 := by
  obtain ⟨hr, _, hq⟩ := ratio_order (K := K) h
  have hr0 := Preorder.ne_of_gt hr
  have hq0 : (q h : K) ≠ 0 := by grind
  exact ⟨weak_contrast_of_large ε h hε hh, stable_cube hq0 hr0 hs n,
    unstable_det hq0 hr0 hs n, unstable_trace_lt hs h n hn⟩

/-- The lower bound on macro length can be chosen independently of the contrast. -/
theorem exists_weak_floquet (natCofinal : ∀ x : K, ∃ h : Nat, x ≤ (h : K))
    {s ε : K} (hs : s * s = 3) (hε : 0 < ε) (minMacro : Nat) :
    ∃ h n : Nat, minMacro ≤ n ∧ 4 * h + 1 ≤ n ∧
      let stable := transfer (q h) (r h) s (Cells.realize n stableWord)
      let unstable := transfer (q h) (r h) s (Cells.realize n unstableWord)
      stiffness (K := K) h .c / stiffness h .r ≤ 1 + ε ∧
        stable.pow 3 = Mat.one ∧ unstable.det = 1 ∧ unstable.trace < -2 := by
  obtain ⟨h, hh⟩ := natCofinal (40 / ε)
  let n := max minMacro (4 * h + 1)
  have hn : 4 * h + 1 ≤ n := Nat.le_max_right _ _
  exact ⟨h, n, Nat.le_max_left _ _, hn, weak_floquet_of_large hs hε h n hh hn⟩

end Ordered

end RollSpectrum.WeakCells
