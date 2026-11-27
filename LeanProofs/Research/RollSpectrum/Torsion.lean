import LeanProofs.Research.RollSpectrum.RollCells
import LeanProofs.Research.RollSpectrum.Homometry
import LeanProofs.Research.RollSpectrum.Substitution

namespace RollSpectrum.Torsion

open Lean.Grind Std
open Cells

def ellipticWord : List Bool := [false, false, true, false, false, true, true, true]

def hyperbolicWord : List Bool := [false, false, false, true, true, false, true, true]

theorem elliptic_correlationTable :
    correlationTable 8 (wordOfList ellipticWord) = [4, 2, 1, 2, 2, 2, 1, 2] := by
  decide

theorem hyperbolic_correlationTable :
    correlationTable 8 (wordOfList hyperbolicWord) = [4, 2, 1, 2, 2, 2, 1, 2] := by
  decide

theorem base_homometric : Homometric 8 (wordOfList ellipticWord) (wordOfList hyperbolicWord) := by
  apply (homometric_iff_table_eq (wordOfList_periodic ellipticWord)
    (wordOfList_periodic hyperbolicWord)).mpr
  exact elliptic_correlationTable.trans hyperbolic_correlationTable.symm

theorem base_pairCounts_eq :
    Substitution.PairCountsEq 8 (wordOfList ellipticWord) (wordOfList hyperbolicWord) := by
  apply Substitution.pairCountsEq_iff_fin.mpr
  show ∀ lag : Fin 8, ∀ a b : Bool,
    Substitution.symbolPairCount 8 (wordOfList ellipticWord) lag.val a b =
      Substitution.symbolPairCount 8 (wordOfList hyperbolicWord) lag.val a b
  decide

theorem base_adjacent_counts (a b : Bool) :
    Substitution.symbolPairCount 8 (wordOfList ellipticWord) 1 a b = 2 ∧
      Substitution.symbolPairCount 8 (wordOfList hyperbolicWord) 1 a b = 2 := by
  cases a <;> cases b <;> decide

variable {K : Type u} [Field K]

theorem elliptic_coarse_product {A : Mat K} (hA : A.pow 3 = Mat.one.neg) :
    monodromy (fun b => bif b then A else J) ellipticWord = A.neg := by
  have cancel (A : Mat K) : (A.mul J).mul J = A.neg := by
    rw [Mat.mul_assoc, J_sq]
    simp
  simp only [Mat.pow_succ, Mat.pow_zero, Mat.mul_one, ← Mat.mul_assoc] at hA
  simp [ellipticWord, monodromy_cons, hA, J_sq, cancel]

theorem hyperbolic_coarse_product (A : Mat K) :
    monodromy (fun b => bif b then A else J) hyperbolicWord =
      (((A.pow 2).mul J).pow 2).neg := by
  simp [hyperbolicWord, monodromy_cons, Mat.pow_succ, Mat.mul_assoc, J_sq]

theorem hyperbolic_coarse_trace {A : Mat K} (htrace : A.trace = 1) (hdet : A.det = 1) :
    (monodromy (fun b => bif b then A else J) hyperbolicWord).trace =
      2 - (A.b - A.c)^2 := by
  have hjdet : (J : Mat K).det = 1 := by
    simp only [J, Mat.det]
    grind
  have htrace' : ((A.pow 2).mul J).trace = A.c - A.b := by
    rw [Mat.pow_succ, Mat.pow_one]
    simp only [Mat.trace, Mat.mul, J] at htrace ⊢
    grind
  have hdet' : ((A.pow 2).mul J).det = 1 := by
    rw [Mat.pow_succ, Mat.pow_one, Mat.det_mul, Mat.det_mul, hdet, hjdet]
    grind
  rw [hyperbolic_coarse_product, Mat.trace_neg, Mat.pow_succ, Mat.pow_one,
    Mat.trace_mul_self, htrace', hdet', Semiring.pow_two]
  grind

theorem hyperbolic_product (s : K) (n : Nat) :
    transfer s (realize n hyperbolicWord) = ((((V s n).pow 2).mul J).pow 2).neg := by
  rw [transfer_realize]
  exact hyperbolic_coarse_product (V s n)

private theorem scale_eq (n : Nat) : (3 : K)^(2*n) = 9^n := by
  induction n with
  | zero => simp [Semiring.pow_zero]
  | succ n ih =>
    have h : (3 : K)^2 = 9 := by grind
    rw [Nat.mul_succ, Semiring.pow_add, ih, h]
    exact (Semiring.pow_succ 9 n).symm

variable [IsCharP K 0]

theorem elliptic_product {s : K} (hs : s*s = 3) (n : Nat) :
    transfer s (realize n ellipticWord) = (V s n).neg := by
  rw [transfer_realize]
  exact elliptic_coarse_product (V_cube hs n)

private theorem scaled_entries (s : K) (n : Nat) :
    let t : K := 3^(2*n)
    V s n = ⟨1/2, 3*s*t/4, -s/(3*t), 1/2⟩ := by
  dsimp
  rw [V_closed, scale_eq]
  have h : (1/9 : K) = (9 : K)⁻¹ := by grind
  rw [h, ← Field.inv_pow]
  apply Mat.ext_mat <;> simp only [Field.div_eq_mul_inv, Field.inv_mul] <;> grind

theorem elliptic_trace {s : K} (hs : s*s = 3) (n : Nat) :
    (transfer s (realize n ellipticWord)).trace = -1 := by
  rw [elliptic_product hs, Mat.trace_neg, scaled_entries, Mat.trace]
  grind

theorem hyperbolic_trace {s : K} (hs : s*s = 3) (n : Nat) :
    let t : K := 3^(2*n)
    (transfer s (realize n hyperbolicWord)).trace = 1/2 - 27*t^2/16 - 1/(3*t^2) := by
  let t : K := 3^(2*n)
  have ht : t ≠ 0 := fun h => (by grind : (3 : K) ≠ 0) (Field.of_pow_eq_zero _ _ h)
  have hti := Field.mul_inv_cancel ht
  have htrace : (V s n).trace = 1 := by
    rw [scaled_entries, Mat.trace]
    grind
  have hdet : (V s n).det = 1 := by
    rw [scaled_entries]
    change (1/2 : K) * (1/2) - (3*s*t/4) * (-s/(3*t)) = 1
    simp only [Field.div_eq_mul_inv, Field.inv_mul]
    grind
  rw [transfer_realize]
  change (monodromy (fun b => bif b then V s n else J) hyperbolicWord).trace = _
  rw [hyperbolic_coarse_trace htrace hdet, scaled_entries]
  change 2 - (3*s*t/4 - (-s/(3*t)))^2 = 1/2 - 27*t^2/16 - 1/(3*t^2)
  simp only [Field.div_eq_mul_inv, Field.inv_mul, Field.inv_pow]
  grind

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

omit [IsCharP K 0] in
private theorem scale_ge_one (n : Nat) : (1 : K) ≤ 9^n := by
  induction n with
  | zero => simp [Semiring.pow_zero, Std.le_refl]
  | succ n ih =>
    rw [Semiring.pow_succ]
    have h := OrderedRing.mul_le_mul_of_nonneg_right ih (show (0 : K) ≤ 9 by grind)
    grind

theorem elliptic_trace_strict {s : K} (hs : s*s = 3) (n : Nat) :
    -2 < (transfer s (realize n ellipticWord)).trace ∧
      (transfer s (realize n ellipticWord)).trace < 2 := by
  rw [elliptic_trace hs]
  grind

theorem hyperbolic_trace_bound {s : K} (hs : s*s = 3) (n : Nat) :
    (3 : K)^(4*n) ≤ -(transfer s (realize n hyperbolicWord)).trace := by
  let t : K := 3^(2*n)
  have ht : 1 ≤ t := by
    rw [show t = (9 : K)^n from scale_eq n]
    exact scale_ge_one n
  have ht0 : 0 < t := by grind
  have hsq : 1 ≤ t^2 := by
    rw [Semiring.pow_two]
    have := OrderedRing.mul_le_mul_of_nonneg_left ht (Preorder.le_of_lt ht0)
    grind
  have hd : 0 < 3*t^2 := OrderedRing.mul_pos (by grind) (by grind)
  have hi : 0 ≤ 1/(3*t^2) := by
    rw [Field.div_eq_mul_inv, Semiring.one_mul]
    exact Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hd)
  have exp : (3 : K)^(4*n) = t^2 := by
    rw [Semiring.pow_two]
    change (3 : K)^(4*n) = 3^(2*n) * 3^(2*n)
    rw [← Semiring.pow_add, show 4*n = 2*n + 2*n by omega]
  rw [exp, hyperbolic_trace hs]
  change t^2 ≤ -(1/2 - 27*t^2/16 - 1/(3*t^2))
  grind

theorem hyperbolic_trace_strict {s : K} (hs : s*s = 3) {n : Nat} (hn : 0 < n) :
    (transfer s (realize n hyperbolicWord)).trace < -2 := by
  have hpow : (9 : K) ≤ (3 : K)^(4*n) := by
    have hn' : 0 < 2*n := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn')
    rw [show 4*n = 2*(2*n) by omega, scale_eq, hm, Semiring.pow_succ]
    have h := OrderedRing.mul_le_mul_of_nonneg_right (scale_ge_one (K := K) m)
      (show (0 : K) ≤ 9 by grind)
    simpa only [Semiring.one_mul] using h
  have := hyperbolic_trace_bound hs n
  grind

end RollSpectrum.Torsion
