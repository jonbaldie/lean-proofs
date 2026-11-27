import LeanProofs.Research.RollSpectrum.WeakCells
import LeanProofs.Research.RollSpectrum.GuardCells
import LeanProofs.Research.RollSpectrum.Damping

namespace RollSpectrum.Transient

open Lean.Grind Std
open Cells (Cell Mat)
open GuardCells (guardedMacroWord guardedRealize guardedStride periodicStream)
open WeakCells (D Di R V transfer stableWord unstableWord)

def stablePrefix (k n : Nat) : List Cell :=
  guardedRealize k n [false, false] ++ List.replicate (4 * k) .j ++
    (List.replicate n [.j, .c]).flatten

def excursionPrefix (n : Nat) : List Cell := .r :: (List.replicate n [.c, .j]).flatten

def stableSuffix (k n : Nat) : List Cell :=
  excursionPrefix n ++ guardedRealize k n [false, false, true, true, true]

def shiftedStable (k n : Nat) : List Cell := stableSuffix k n ++ stablePrefix k n

theorem stable_split (k n : Nat) :
    guardedRealize k n stableWord = stablePrefix k n ++ stableSuffix k n := by
  simp only [stableWord, stablePrefix, stableSuffix, excursionPrefix, guardedRealize,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have active : guardedMacroWord k n true =
      List.replicate (4 * k) .j ++ (List.replicate n [.j, .c]).flatten ++
        excursionPrefix n := by
    simp [guardedMacroWord, Cells.macroWord, excursionPrefix, List.append_assoc]
  simp only [active, excursionPrefix, List.append_assoc]

theorem shifted_split (k n : Nat) :
    shiftedStable k n = excursionPrefix n ++
      (guardedRealize k n [false, false, true, true, true] ++ stablePrefix k n) :=
  List.append_assoc ..

theorem shifted_length (k n : Nat) :
    (shiftedStable k n).length = (guardedRealize k n stableWord).length := by
  rw [stable_split, shiftedStable, List.length_append, List.length_append, Nat.add_comm]

theorem periodicStream_rotate (default : α) (xs ys : List α) (i : Nat) :
    periodicStream default (ys ++ xs) i = periodicStream default (xs ++ ys) (i + xs.length) := by
  by_cases h : 0 < xs.length + ys.length
  · let l := xs.length + ys.length
    let j := i % l
    have hj : j < l := Nat.mod_lt _ h
    have hl : (xs ++ ys).length = l := List.length_append
    have hl' : (ys ++ xs).length = l := by rw [List.length_append, Nat.add_comm]
    simp only [periodicStream, Substitution.cyclicWordOfList, List.headD_eq_head?_getD,
      List.head?_drop]
    rw [hl, hl', ← Nat.mod_add_mod i l xs.length]
    change (ys ++ xs)[j]?.getD default = (xs ++ ys)[(j + xs.length) % l]?.getD default
    by_cases hjy : j < ys.length
    · rw [Nat.mod_eq_of_lt (show j + xs.length < l by dsimp [l]; omega),
        List.getElem?_append_left hjy, List.getElem?_append_right (by omega),
        Nat.add_sub_cancel]
    · have hmod : (j + xs.length) % l = j - ys.length := by
        rw [Nat.mod_eq_sub_mod (show l ≤ j + xs.length by dsimp [l]; omega),
          show j + xs.length - l = j - ys.length by dsimp [l]; omega,
          Nat.mod_eq_of_lt (by omega)]
      rw [hmod, List.getElem?_append_right (by omega), List.getElem?_append_left
        (show j - ys.length < xs.length by dsimp [l] at hj; omega)]
  · have hx : xs = [] := List.length_eq_zero_iff.mp (by omega)
    have hy : ys = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hx, hy]

theorem shifted_stream (k n i : Nat) :
    periodicStream Cell.j (shiftedStable k n) i =
      periodicStream Cell.j (guardedRealize k n stableWord) (i + (stablePrefix k n).length) := by
  rw [stable_split]
  exact periodicStream_rotate Cell.j _ _ i

private theorem sumSites_shift {l : Nat} (f : Nat → Nat)
    (h : ∀ i, f (i + l) = f i) (a : Nat) :
    sumSites l (fun i => f (i + a)) = sumSites l f := by
  induction a with
  | zero => simp
  | succ a ih =>
    calc
      sumSites l (fun i => f (i + (a + 1))) =
          sumSites l (fun i => f ((i + 1) + a)) := by
        apply sumSites_congr
        intro i _
        rw [show i + (a + 1) = i + 1 + a by omega]
      _ = sumSites l (fun i => f (i + a)) := by
        apply sumSites_shift_one l (fun i => f (i + a))
        simpa only [Nat.zero_add, Nat.add_comm l] using h a
      _ = sumSites l f := ih

/-- A count can inspect any collection of future offsets relative to its sampling site. -/
theorem shifted_observation_counts (k n : Nat) (observe : (Nat → Cell) → Nat) :
    sumSites (shiftedStable k n).length
      (fun i => observe (fun j => periodicStream Cell.j (shiftedStable k n) (i + j))) =
    sumSites (guardedRealize k n stableWord).length
      (fun i => observe (fun j => periodicStream Cell.j (guardedRealize k n stableWord) (i + j))) := by
  rw [shifted_length]
  let word := guardedRealize k n stableWord
  let f (i : Nat) := observe (fun j => periodicStream Cell.j word (i + j))
  have h (i : Nat) : f (i + word.length) = f i := by
    unfold f
    congr 1
    funext j
    rw [show i + word.length + j = i + j + word.length by omega,
      GuardCells.periodicStream_periodic]
  rw [← sumSites_shift f h (stablePrefix k n).length]
  apply sumSites_congr
  intro i _
  unfold f
  congr 1
  funext j
  rw [shifted_stream, show i + j + (stablePrefix k n).length =
    i + (stablePrefix k n).length + j by omega]

section Field

variable {K : Type u} [Field K] [IsCharP K 0]

omit [IsCharP K 0] in
theorem transfer_guarded (q r s : K) (k n : Nat) (word : List Bool) :
    transfer q r s (guardedRealize k n word) = transfer q r s (Cells.realize n word) :=
  GuardCells.monodromy_guardedRealize (WeakCells.cellMatrix q r s) Cells.J_pow_four k n word

omit [IsCharP K 0] in
private theorem transfer_append (q r s : K) (xs ys : List Cell) :
    transfer q r s (xs ++ ys) = (transfer q r s ys).mul (transfer q r s xs) :=
  Cells.monodromy_append _ xs ys

private theorem D_inverse (q : K) (hq : q ≠ 0) :
    (D q).mul (Di q) = Mat.one ∧ (Di q).mul (D q) = Mat.one := by
  constructor <;> apply Mat.ext_mat <;>
    simp only [D, Di, Mat.mul, Mat.one] <;> grind

omit [IsCharP K 0] in
private theorem stablePrefix_transfer (q r s : K) (k n : Nat) :
    transfer q r s (stablePrefix k n) = ((Di q).pow n).neg := by
  rw [stablePrefix, transfer_append, transfer_append, transfer_guarded,
    WeakCells.transfer_realize]
  have hg : transfer q r s (List.replicate (4 * k) .j) = Mat.one :=
    GuardCells.monodromy_guard (WeakCells.cellMatrix q r s) Cells.J_pow_four k
  rw [hg, Mat.one_mul]
  simp only [transfer, Cells.monodromy_repeat, Cells.monodromy_cons,
    Cells.monodromy_nil, WeakCells.cellMatrix, WeakCells.transferMacro,
    Mat.one_mul, WeakCells.CJ, Cells.J_sq, Mat.mul_neg, Mat.mul_one]

theorem stable_transfer {q r s : K} (hq : q ≠ 0) (hr : r ≠ 0) (hs : s * s = 3)
    (k n : Nat) : transfer q r s (guardedRealize k n stableWord) = (V q r s n).neg := by
  rw [transfer_guarded, WeakCells.stable_transfer hq hr hs]

theorem shifted_transfer {q r s : K} (hq : q ≠ 0) (hr : r ≠ 0) (hs : s * s = 3)
    (k n : Nat) : transfer q r s (shiftedStable k n) = (R r s).neg := by
  have hsplit := stable_transfer hq hr hs k n
  rw [stable_split, transfer_append, stablePrefix_transfer, Mat.mul_neg, V] at hsplit
  have hi := Mat.pow_mul_pow_eq_one (D_inverse q hq).2 n
  have htail : transfer q r s (stableSuffix k n) = ((D q).pow n).mul (R r s) := by
    have h := congrArg (fun A : Mat K => A.neg.mul ((D q).pow n)) hsplit
    simp only [Mat.neg_neg, Mat.mul_assoc, hi, Mat.mul_one] at h
    exact h
  rw [shiftedStable, transfer_append, stablePrefix_transfer, htail, Mat.neg_mul,
    ← Mat.mul_assoc, hi, Mat.one_mul]

theorem shifted_conjugate {q r s : K} (hq : q ≠ 0) (hr : r ≠ 0) (hs : s * s = 3)
    (k n : Nat) :
    transfer q r s (shiftedStable k n) =
      ((Di q).pow n).mul ((transfer q r s (guardedRealize k n stableWord)).mul ((D q).pow n)) := by
  have hi := Mat.pow_mul_pow_eq_one (D_inverse q hq).2 n
  rw [shifted_transfer hq hr hs, stable_transfer hq hr hs, V, Mat.neg_mul, Mat.mul_neg]
  simp only [Mat.mul_assoc, hi, Mat.mul_one]
  rw [← Mat.mul_assoc, hi, Mat.one_mul]

omit [IsCharP K 0] in
theorem excursion_transfer (q r s : K) (n : Nat) :
    transfer q r s (excursionPrefix n) = ((D q).pow n).mul (R r s) := by
  simp only [excursionPrefix, transfer, Cells.monodromy_cons, Cells.monodromy_repeat,
    Cells.monodromy_nil, WeakCells.cellMatrix, Mat.one_mul, WeakCells.JC]

omit [IsCharP K 0] in
private theorem transfer_repeat (q r s : K) (word : List Cell) (m : Nat) :
    transfer q r s (List.replicate m word).flatten = (transfer q r s word).pow m :=
  Cells.monodromy_repeat _ _ _

omit [IsCharP K 0] in
private theorem transfer_pow_mod {q r s : K} {word : List Cell}
    (h : (transfer q r s word).pow 3 = Mat.one) (m : Nat) :
    transfer q r s (List.replicate m word).flatten = (transfer q r s word).pow (m % 3) := by
  rw [transfer_repeat, Cells.pow_mod_of_pow_eq_one h]

theorem stable_period_powers {q r s : K} (hq : q ≠ 0) (hr : r ≠ 0) (hs : s * s = 3)
    (k n m : Nat) :
    transfer q r s (List.replicate m (guardedRealize k n stableWord)).flatten =
      ((V q r s n).neg).pow (m % 3) := by
  rw [transfer_pow_mod _ m, stable_transfer hq hr hs]
  rw [transfer_guarded]
  exact WeakCells.stable_cube hq hr hs n

theorem shifted_period_powers {q r s : K} (hq : q ≠ 0) (hr : r ≠ 0) (hs : s * s = 3)
    (k n m : Nat) :
    transfer q r s (List.replicate m (shiftedStable k n)).flatten =
      ((R r s).neg).pow (m % 3) := by
  rw [transfer_pow_mod _ m, shifted_transfer hq hr hs]
  rw [shifted_transfer hq hr hs]
  apply Cells.neg_cube_of_cube_neg_one
  simpa only [V, Mat.pow_zero, Mat.one_mul, Mat.mul_one] using WeakCells.V_cube hq hr hs 0

omit [IsCharP K 0] in
def angleGain (q r s : K) (n : Nat) : K := s * q ^ (2 * n) / (2 * r)

omit [IsCharP K 0] in
def velocityGain (q r s : K) (n : Nat) : K := s * r / (2 * q ^ (2 * n))

theorem stable_entries {q r s : K} (hq : q ≠ 0) (hr : r ≠ 0) (hs : s * s = 3)
    (k n : Nat) :
    transfer q r s (guardedRealize k n stableWord) =
      ⟨-(1 / 2), -angleGain q r s n, velocityGain q r s n, -(1 / 2)⟩ := by
  rw [stable_transfer hq hr hs, WeakCells.V_entries q r s n hq]
  apply Mat.ext_mat <;> simp only [Mat.neg, angleGain, velocityGain] <;> grind

theorem stable_velocity {q r s : K} (hq : q ≠ 0) (hr : r ≠ 0) (hs : s * s = 3)
    (k n : Nat) :
    (transfer q r s (guardedRealize k n stableWord)).act (0, 1) =
      (-angleGain q r s n, -(1 / 2)) := by
  rw [stable_entries hq hr hs]
  apply Prod.ext <;> simp only [Mat.act] <;> grind

private theorem gain_product {q r s : K} (hq : q ≠ 0) (hr : r ≠ 0) (hs : s * s = 3)
    (n : Nat) : angleGain q r s n * velocityGain q r s n = 3 / 4 := by
  have ht : q ^ (2 * n) ≠ 0 := fun h => hq (Field.of_pow_eq_zero q _ h)
  simp only [angleGain, velocityGain]
  grind [Field.div_eq_mul_inv, Field.inv_mul]

theorem stable_square_entries {q r s : K} (hq : q ≠ 0) (hr : r ≠ 0) (hs : s * s = 3)
    (k n : Nat) :
    (transfer q r s (guardedRealize k n stableWord)).pow 2 =
      ⟨-(1 / 2), angleGain q r s n, -velocityGain q r s n, -(1 / 2)⟩ := by
  have h := gain_product hq hr hs n
  rw [Mat.pow_succ, Mat.pow_one, stable_entries hq hr hs]
  apply Mat.ext_mat <;> simp only [Mat.mul] <;> grind

theorem stable_order_three {q r s : K} (hq : q ≠ 0) (hr : r ≠ 0) (hs : s * s = 3)
    (k n m : Nat) :
    (transfer q r s (guardedRealize k n stableWord)).pow m = Mat.one ↔ m % 3 = 0 := by
  rw [← transfer_repeat, stable_period_powers hq hr hs, ← stable_transfer hq hr hs k n]
  have hcases : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hcases with h | h | h
  · simp [h]
  · rw [h, Mat.pow_one, stable_entries hq hr hs]
    simp only [Nat.reduceEqDiff, iff_false]
    intro eq
    have ha := congrArg Mat.a eq
    simp only [Mat.one] at ha
    grind
  · rw [h, stable_square_entries hq hr hs]
    simp only [Nat.reduceEqDiff, iff_false]
    intro eq
    have ha := congrArg Mat.a eq
    simp only [Mat.one] at ha
    grind

omit [IsCharP K 0] in
private theorem D_angle (q : K) (n : Nat) (v : K × K) :
    (((D q).pow n).act v).1 = q ^ n * v.1 := by
  induction n generalizing v with
  | zero => rw [Mat.pow_zero, Mat.act_one, Semiring.pow_zero, Semiring.one_mul]
  | succ n ih =>
    rw [Mat.pow_succ, Mat.act_mul, Semiring.pow_succ]
    change q * (((D q).pow n).act v).1 + 0 * (((D q).pow n).act v).2 = _
    rw [ih]
    grind

omit [IsCharP K 0] in
theorem shifted_excursion (q r s : K) (n : Nat) :
    ((transfer q r s (excursionPrefix n)).act (1, 0)).1 = q ^ n / 2 := by
  rw [excursion_transfer, Mat.act_mul, D_angle]
  simp only [R, Mat.act]
  grind

/-- The R-frequency quadratic energy in the normalized angle and velocity. -/
def phaseEnergy (r : K) (v : K × K) : K := (r * v.1)^2 + v.2^2

theorem shifted_energy {q r s : K} (hq : q ≠ 0) (hr : r ≠ 0) (hs : s * s = 3)
    (k n m : Nat) (v : K × K) :
    phaseEnergy r ((transfer q r s (List.replicate m (shiftedStable k n)).flatten).act v) =
      phaseEnergy r v := by
  have hstep (v : K × K) : phaseEnergy r ((R r s).neg.act v) = phaseEnergy r v := by
    simp only [phaseEnergy, R, Mat.neg, Mat.act]
    grind [Field.div_eq_mul_inv, Field.inv_mul]
  rw [transfer_repeat, shifted_transfer hq hr hs]
  induction m with
  | zero => rw [Mat.pow_zero, Mat.act_one]
  | succ m ih => rw [Mat.pow_succ, Mat.act_mul, hstep, ih]

theorem unstable_entries {q r s : K} (hq : q ≠ 0) (hr : r ≠ 0) (hs : s * s = 3)
    (k n : Nat) :
    let b := angleGain q r s n
    let e := velocityGain q r s n
    transfer q r s (guardedRealize k n unstableWord) =
      ⟨1 / 4 - b^2, -((b + e) / 2), (b + e) / 2, 1 / 4 - e^2⟩ := by
  have hv : (V q r s n).pow 2 =
      ⟨-(1 / 2), angleGain q r s n, -velocityGain q r s n, -(1 / 2)⟩ := by
    have h := stable_square_entries hq hr hs 0 n
    rw [stable_transfer hq hr hs, Mat.pow_succ, Mat.pow_one,
      Mat.mul_neg, Mat.neg_mul, Mat.neg_neg] at h
    rwa [Mat.pow_succ, Mat.pow_one]
  dsimp only
  rw [transfer_guarded, WeakCells.unstable_transfer, Mat.pow_succ, Mat.pow_one, hv]
  apply Mat.ext_mat <;> simp only [Cells.J, Mat.mul, Mat.neg] <;> grind

theorem unstable_trace_from_stable {q r s : K} (hq : q ≠ 0) (hr : r ≠ 0) (hs : s * s = 3)
    (k n : Nat) :
    let stable := transfer q r s (guardedRealize k n stableWord)
    (transfer q r s (guardedRealize k n unstableWord)).trace = 2 - (-stable.b + stable.c)^2 := by
  dsimp only
  have h := gain_product hq hr hs n
  rw [unstable_entries hq hr hs, stable_entries hq hr hs]
  simp only [Mat.trace]
  grind

theorem unit_angle_comparison {q r s : K} (hq : q ≠ 0) (hr : r ≠ 0) (hs : s * s = 3)
    (k n : Nat) :
    let b := angleGain q r s n
    let e := velocityGain q r s n
    (transfer q r s (guardedRealize k n stableWord)).act (1, 0) = (-(1 / 2), e) ∧
      (transfer q r s (guardedRealize k n unstableWord)).act (1, 0) =
        (1 / 4 - b^2, (b + e) / 2) := by
  dsimp only
  rw [stable_entries hq hr hs, unstable_entries hq hr hs]
  constructor <;> apply Prod.ext <;> simp only [Mat.act] <;> grind

omit [IsCharP K 0] in
private theorem signed_power_angle (A : Mat K) (m : Nat) (v : K × K) :
    (A.neg.pow m).act v = Mat.scale ((-1 : K)^m) ((A.pow m).act v) := by
  induction m with
  | zero =>
    simp only [Mat.pow_zero, Mat.act_one, Semiring.pow_zero, Mat.scale, Semiring.one_mul]
  | succ m ih =>
    rw [Mat.pow_succ, Mat.act_mul, ih, Mat.act_scale, Mat.pow_succ, Mat.act_mul,
      Semiring.pow_succ]
    apply Prod.ext <;> simp only [Mat.act, Mat.neg, Mat.scale] <;> grind

omit [IsCharP K 0] in
private theorem first_coordinate_recurrence (A : Mat K) (m : Nat) (v : K × K) :
    ((A.pow (m + 2)).act v).1 =
      A.trace * ((A.pow (m + 1)).act v).1 - A.det * ((A.pow m).act v).1 := by
  rw [show m + 2 = (m + 1) + 1 by omega, Mat.pow_succ A (m + 1), Mat.act_mul,
    Mat.pow_succ A m, Mat.act_mul]
  generalize (A.pow m).act v = w
  simp only [Mat.act, Mat.trace, Mat.det]
  grind

omit [IsCharP K 0] in
def dampedAct (g a q r s : K) (word : List Cell) (v : K × K) : K × K :=
  (Damping.run (fun cell => Damping.damp g a (WeakCells.cellMatrix q r s cell)) word).act v

omit [IsCharP K 0] in
theorem damped_state (g a q r s : K) (word : List Cell) (v : K × K) :
    dampedAct g a q r s word v =
      Mat.scale (a ^ word.length)
        ((Damping.shear (-g)).act ((transfer q r s word).act ((Damping.shear g).act v))) := by
  have run_eq (word : List Cell) :
      Damping.run (WeakCells.cellMatrix q r s) word = transfer q r s word := by
    induction word with
    | nil => rfl
    | cons cell word ih =>
      rw [Damping.run, ih]
      rfl
  have act_dilate (x : K) (A : Mat K) :
      (Damping.dilate x A).act v = Mat.scale x (A.act v) := by
    apply Prod.ext <;> simp only [Damping.dilate, Mat.act, Mat.scale] <;> grind
  rw [dampedAct, Damping.run_damped, run_eq, Damping.damp, act_dilate, Mat.act_mul, Mat.act_mul]

omit [IsCharP K 0] in
theorem damped_angle (g a q r s : K) (word : List Cell) (θ v : K) :
    (dampedAct g a q r s word (θ, v)).1 =
      a ^ word.length * ((transfer q r s word).act (θ, v + g * θ)).1 := by
  have hin : (Damping.shear g).act (θ, v) = (θ, v + g * θ) := by
    apply Prod.ext <;> simp only [Mat.act, Damping.shear] <;> grind
  rw [damped_state, hin]
  simp only [Mat.scale, Mat.act, Damping.shear]
  grind

theorem damped_stable_velocity {q r s : K} (hq : q ≠ 0) (hr : r ≠ 0) (hs : s * s = 3)
    (g a : K) (k n : Nat) :
    (dampedAct g a q r s (guardedRealize k n stableWord) (0, 1)).1 =
      -(a ^ (8 * guardedStride k n) * angleGain q r s n) := by
  rw [damped_angle, show (1 : K) + g * 0 = 1 by grind, stable_velocity hq hr hs,
    GuardCells.guardedRealize_length]
  change a ^ (8 * guardedStride k n) * -angleGain q r s n = _
  grind

omit [IsCharP K 0] in
theorem damped_stable_gain_scale (q r s a : K) (k n : Nat) :
    a ^ (8 * guardedStride k n) * angleGain q r s n =
      (a ^ (8 * (4 * k + 1)) * (s / (2 * r))) * (a ^ 32 * q ^ 2) ^ n := by
  rw [angleGain, show 8 * guardedStride k n = 8 * (4 * k + 1) + 32 * n by
    unfold guardedStride; omega, Semiring.pow_add, Cells.scalar_pow_mul a 32 n,
    Cells.scalar_pow_mul q 2 n, CommSemiring.mul_pow]
  grind [Field.div_eq_mul_inv]

omit [IsCharP K 0] in
theorem damped_excursion (q r s g a : K) (n : Nat) :
    (dampedAct g a q r s (excursionPrefix n) (1, -g)).1 =
      (a / 2) * (a ^ 2 * q) ^ n := by
  rw [damped_angle, show -g + g * 1 = 0 by grind, shifted_excursion]
  have hl : (excursionPrefix n).length = 2 * n + 1 := by
    simp [excursionPrefix, List.length_flatten]
    omega
  rw [hl, Semiring.pow_succ, Cells.scalar_pow_mul a 2 n, CommSemiring.mul_pow]
  grind [Field.div_eq_mul_inv]

theorem damped_stable_period_state {q r s : K} (hq : q ≠ 0) (hr : r ≠ 0) (hs : s * s = 3)
    (g a : K) (k n m : Nat) (v : K × K) :
    let word := guardedRealize k n stableWord
    dampedAct g a q r s (List.replicate m word).flatten v =
      Mat.scale ((a ^ word.length) ^ m)
        ((Damping.shear (-g)).act (((V q r s n).neg.pow (m % 3)).act
          ((Damping.shear g).act v))) := by
  dsimp only
  rw [damped_state, stable_period_powers hq hr hs]
  simp only [List.length_flatten, List.map_replicate, List.sum_replicate_nat,
    Nat.mul_comm m, Cells.scalar_pow_mul]

end Field

section Ordered

variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K]

open Field.IsOrdered OrderedRing
attribute [local instance] Semiring.natCast

private theorem exists_mul_pow_gt (natCofinal : ∀ x : K, ∃ n : Nat, x ≤ (n : K))
    {a c : K} (ha : 1 < a) (hc : 0 < c) (B : K) : ∃ n : Nat, B < c * a^n := by
  have ha' : 0 < a := by grind
  have hd : 0 < c * (a - 1) := mul_pos hc (by grind)
  obtain ⟨n, hn⟩ := natCofinal (1 + B / (c * (a - 1)))
  have hdiv : B / (c * (a - 1)) < (n : K) := by grind
  have hB := mul_lt_mul_of_pos_right hdiv hd
  rw [Field.div_mul_cancel (Preorder.ne_of_gt hd)] at hB
  have hbound (m : Nat) : 1 + (m : K) * (a - 1) ≤ a^m := by
    induction m with
    | zero => simp only [Semiring.natCast_zero, Semiring.pow_zero]; grind
    | succ m ih =>
      rw [Semiring.natCast_succ, Semiring.pow_succ]
      have hm : (0 : K) ≤ (m : K) := natCast_nonneg
      have hmul := mul_le_mul_of_nonneg_right ih (Preorder.le_of_lt ha')
      have hsq := mul_nonneg (mul_nonneg hm (show 0 ≤ a - 1 by grind))
        (show 0 ≤ a - 1 by grind)
      grind
  have hscaled := mul_le_mul_of_nonneg_left (hbound n) (Preorder.le_of_lt hc)
  exact ⟨n, by grind⟩

theorem exists_large_stable_angle (natCofinal : ∀ x : K, ∃ n : Nat, x ≤ (n : K))
    {q r s : K} (hq : 1 < q) (hr : 0 < r) (hs : s * s = 3) (hspos : 0 < s)
    (k : Nat) (B : K) :
    ∃ n : Nat, B < -((transfer q r s (guardedRealize k n stableWord)).act (0, 1)).1 ∧
      (transfer q r s (guardedRealize k n stableWord)).pow 3 = Mat.one := by
  have hq' : q ≠ 0 := by grind
  have hr' := Preorder.ne_of_gt hr
  have hb : 0 < s / (2 * r) := by
    rw [Field.div_eq_mul_inv]
    exact mul_pos hspos (inv_pos_iff.mpr (by grind))
  have hbase := Cells.scalar_one_lt_pow hq (show 0 < (2 : Nat) by decide)
  obtain ⟨n, hn⟩ := exists_mul_pow_gt natCofinal hbase hb B
  refine ⟨n, ?_, ?_⟩
  · rw [stable_velocity hq' hr' hs]
    simp only [angleGain, Cells.scalar_pow_mul q 2 n]
    grind [Field.div_eq_mul_inv]
  · exact (stable_order_three hq' hr' hs k n 3).mpr rfl

theorem exists_large_shifted_excursion (natCofinal : ∀ x : K, ∃ n : Nat, x ≤ (n : K))
    {q : K} (hq : 1 < q) (r s B : K) :
    ∃ n : Nat, B < ((transfer q r s (excursionPrefix n)).act (1, 0)).1 := by
  obtain ⟨n, hn⟩ := exists_mul_pow_gt natCofinal hq (show 0 < (1 / 2 : K) by grind) B
  refine ⟨n, ?_⟩
  rw [shifted_excursion]
  grind [Field.div_eq_mul_inv]

theorem damped_phase_tradeoff (natCofinal : ∀ x : K, ∃ n : Nat, x ≤ (n : K))
    {q r s a : K} (hq : 0 < q) (hr : 0 < r) (hs : s * s = 3) (hspos : 0 < s)
    (ha : 0 < a) (hperiod : a^32 * q^2 ≤ 1) (hexcursion : 1 < a^2 * q)
    (g : K) (k : Nat) (B : K) :
    (∀ n : Nat, -(dampedAct g a q r s (guardedRealize k n stableWord) (0, 1)).1 ≤
      a ^ (8 * (4 * k + 1)) * (s / (2 * r))) ∧
    ∃ n : Nat, B < (dampedAct g a q r s (excursionPrefix n) (1, -g)).1 := by
  constructor
  · intro n
    rw [damped_stable_velocity (Preorder.ne_of_gt hq) (Preorder.ne_of_gt hr) hs]
    have hneg (x : K) : -(-x) = x := by grind
    rw [hneg, damped_stable_gain_scale]
    have ha' := Preorder.le_of_lt ha
    have hq' := Preorder.le_of_lt hq
    have hp := mul_nonneg (Cells.scalar_pow_nonneg ha' 32) (Cells.scalar_pow_nonneg hq' 2)
    have hf : 0 ≤ s / (2 * r) := by
      rw [Field.div_eq_mul_inv]
      exact mul_nonneg (Preorder.le_of_lt hspos) (Preorder.le_of_lt (inv_pos_iff.mpr (by grind)))
    have hb := Cells.scalar_pow_le_pow hp hperiod n
    have h := mul_le_mul_of_nonneg_left hb
      (mul_nonneg (Cells.scalar_pow_nonneg ha' (8 * (4 * k + 1))) hf)
    simpa only [Semiring.one_pow, Semiring.mul_one] using h
  · obtain ⟨n, hn⟩ := exists_mul_pow_gt natCofinal hexcursion
      (show 0 < a / 2 by grind) B
    exact ⟨n, by rwa [damped_excursion]⟩

/-- Exponential angle growth from the same unit-angle state used for the stable word. -/
theorem unstable_unit_angle_growth {q r s g : K} (hq : q ≠ 0) (hr : r ≠ 0)
    (hs : s * s = 3) (hg : 1 < g) (k n : Nat)
    (hfirst : g ≤ (angleGain q r s n)^2 - 1 / 4)
    (htrace : g + 1 ≤ (angleGain q r s n + velocityGain q r s n)^2 - 2) (m : Nat) :
    g^m ≤ (-1 : K)^m *
      ((transfer q r s (List.replicate m (guardedRealize k n unstableWord)).flatten).act
        (1, 0)).1 := by
  let U := transfer q r s (guardedRealize k n unstableWord)
  let x (j : Nat) := ((U.neg.pow j).act (1, 0)).1
  have hd : U.neg.det = 1 := by
    dsimp only [U]
    rw [Mat.det_neg, transfer_guarded]
    exact WeakCells.unstable_det hq hr hs n
  have ht : g + 1 ≤ U.neg.trace := by
    rw [Mat.trace_neg, unstable_trace_from_stable hq hr hs, stable_entries hq hr hs]
    grind
  have h0 : x 0 = 1 := by simp [x, Mat.act_one]
  have h1 : g ≤ x 1 := by
    dsimp only [x, U]
    rw [Mat.pow_one, unstable_entries hq hr hs]
    dsimp only [Mat.act, Mat.neg]
    grind
  have hrec (j : Nat) : x (j + 2) = U.neg.trace * x (j + 1) - x j := by
    simpa only [x, hd, Semiring.one_mul] using first_coordinate_recurrence U.neg j (1, 0)
  have hg0 : 0 < g := by grind
  have hstep (j : Nat) : g^j ≤ x j ∧ g * x j ≤ x (j + 1) := by
    induction j with
    | zero =>
      rw [h0, Semiring.pow_zero, Semiring.mul_one]
      exact ⟨by grind, h1⟩
    | succ j ih =>
      have hj0 := Cells.scalar_pow_nonneg (Preorder.le_of_lt hg0) j
      have hx0 : 0 ≤ x j := by grind
      have hxg : x j ≤ g * x j := by
        simpa only [Semiring.one_mul] using
          mul_le_mul_of_nonneg_right (Preorder.le_of_lt hg) hx0
      have hnext := mul_le_mul_of_nonneg_left ih.1 (Preorder.le_of_lt hg0)
      have htr := mul_le_mul_of_nonneg_right ht (show 0 ≤ x (j + 1) by grind)
      rw [Semiring.pow_succ, hrec]
      grind
  rw [transfer_repeat]
  have h := (hstep m).1
  unfold x at h
  rw [signed_power_angle] at h
  exact h

theorem stable_unit_angle_return {q r s : K} (hq : q ≠ 0) (hr : r ≠ 0)
    (hs : s * s = 3) (k n m : Nat) :
    (transfer q r s (List.replicate (3 * m) (guardedRealize k n stableWord)).flatten).act
      (1, 0) = (1, 0) := by
  rw [stable_period_powers hq hr hs, Nat.mul_mod_right, Mat.pow_zero, Mat.act_one]

theorem weak_shifted_excursion (natCofinal : ∀ x : K, ∃ n : Nat, x ≤ (n : K))
    {s ε : K} (hs : s * s = 3) (hε : 0 < ε) (k : Nat) (B : K) :
    ∃ h n : Nat,
      WeakCells.stiffness (K := K) h .c / WeakCells.stiffness h .r ≤ 1 + ε ∧
      transfer (WeakCells.q h) (WeakCells.r h) s (shiftedStable k n) =
        (R (WeakCells.r h) s).neg ∧
      B < ((transfer (WeakCells.q h) (WeakCells.r h) s (excursionPrefix n)).act (1, 0)).1 := by
  obtain ⟨h, hweak⟩ := WeakCells.exists_weak_contrast natCofinal ε hε
  obtain ⟨hr, _, hq⟩ := WeakCells.ratio_order (K := K) h
  obtain ⟨n, hlarge⟩ := exists_large_shifted_excursion natCofinal hq (WeakCells.r h) s B
  exact ⟨h, n, hweak h (Nat.le_refl h),
    shifted_transfer (by grind) (Preorder.ne_of_gt hr) hs k n, hlarge⟩

theorem damped_tradeoff_parameters :
    (3 / 4 : K)^32 * (3 : K)^2 ≤ 1 ∧ 1 < (3 / 4 : K)^2 * (3 : K) := by
  have hb : (3 / 4 : K)^4 ≤ 1 / 3 := by grind
  have hle := Cells.scalar_pow_le_pow
    (Cells.scalar_pow_nonneg (show (0 : K) ≤ 3 / 4 by grind) 4) hb 8
  have hpow : (3 / 4 : K)^32 ≤ (1 / 3 : K)^8 := by
    rwa [show (32 : Nat) = 4 * 8 by decide, Cells.scalar_pow_mul]
  have h := mul_le_mul_of_nonneg_right hpow (show (0 : K) ≤ (3 : K)^2 by grind)
  constructor <;> grind

end Ordered

end RollSpectrum.Transient
