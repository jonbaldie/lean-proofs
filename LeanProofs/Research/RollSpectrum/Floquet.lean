import LeanProofs.Research.RollSpectrum.BinaryCells

namespace RollSpectrum.Cells

open Lean.Grind Std

section Algebra

variable {K : Type u} [CommRing K]

theorem neg_cube_of_cube_neg_one {A : Mat K} (h : A.pow 3 = Mat.one.neg) :
    A.neg.pow 3 = Mat.one := by
  simp only [Mat.pow_succ, Mat.pow_zero, Mat.mul_one, Mat.neg_mul, Mat.mul_neg,
    Mat.neg_neg] at h ⊢
  rw [h, Mat.neg_neg]

theorem pow_mod_of_pow_eq_one {A : Mat K} {m : Nat} (h : A.pow m = Mat.one)
    (cycles : Nat) : A.pow cycles = A.pow (cycles % m) := by
  conv => lhs; rw [← Nat.mod_add_div cycles m, Mat.pow_add, Mat.pow_mul, h, Mat.one_pow,
    Mat.mul_one]

private theorem eigen_of_char {A : Mat K} {x : K}
    (hone : (1 : K) ≠ 0) (h : x*x - A.trace*x + A.det = 0) :
    ∃ v : K × K, v ≠ (0, 0) ∧ A.act v = Mat.scale x v := by
  have e₁ : A.act (A.b, x - A.a) = Mat.scale x (A.b, x - A.a) := by
    apply Prod.ext <;> simp only [Mat.act, Mat.scale, Mat.trace, Mat.det] at h ⊢ <;> grind
  have e₂ : A.act (x - A.d, A.c) = Mat.scale x (x - A.d, A.c) := by
    apply Prod.ext <;> simp only [Mat.act, Mat.scale, Mat.trace, Mat.det] at h ⊢ <;> grind
  classical
  by_cases h₁ : (A.b, x - A.a) = (0, 0)
  · by_cases h₂ : (x - A.d, A.c) = (0, 0)
    · have hb := congrArg Prod.fst h₁
      have ha := congrArg Prod.snd h₁
      have hc := congrArg Prod.snd h₂
      refine ⟨(1, 0), ?_, ?_⟩
      · intro he
        exact hone (congrArg Prod.fst he)
      · apply Prod.ext <;> simp only [Mat.act, Mat.scale] <;> grind
    · exact ⟨_, h₂, e₂⟩
  · exact ⟨_, h₁, e₁⟩

theorem scalar_pow_mul (a : K) (m n : Nat) : a^(m*n) = (a^m)^n := by
  induction n with
  | zero => rw [Nat.mul_zero, Semiring.pow_zero, Semiring.pow_zero]
  | succ n ih => rw [Nat.mul_succ, Semiring.pow_add, ih, Semiring.pow_succ]

end Algebra

section Order

variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K]

def HasNonnegSquareRoots (K : Type u) [Lean.Grind.Semiring K] [LE K] : Prop :=
  ∀ x : K, 0 ≤ x → ∃ y : K, 0 ≤ y ∧ y * y = x

theorem scalar_pow_nonneg {a : K} (ha : 0 ≤ a) (n : Nat) : 0 ≤ a^n := by
  induction n with
  | zero => simp only [Semiring.pow_zero]; grind
  | succ n ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ih ha

theorem scalar_pow_le_pow {a b : K} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) :
    a^n ≤ b^n := by
  induction n with
  | zero => simp [Semiring.pow_zero, Std.le_refl]
  | succ n ih =>
    rw [Semiring.pow_succ, Semiring.pow_succ]
    exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left hab (scalar_pow_nonneg ha n))
      (OrderedRing.mul_le_mul_of_nonneg_right ih (Std.le_trans ha hab))

theorem scalar_pow_mono_exponent {a : K} (ha : 1 ≤ a) {m n : Nat} (h : m ≤ n) :
    a^m ≤ a^n := by
  have hn : n = m + (n - m) := by omega
  conv => rhs; rw [hn, Semiring.pow_add]
  have hi : 1 ≤ a^(n-m) := by
    simpa only [Semiring.one_pow] using scalar_pow_le_pow (by grind : (0 : K) ≤ 1) ha (n-m)
  have hpos : (0 : K) ≤ a := by grind
  simpa only [Semiring.mul_one] using
    OrderedRing.mul_le_mul_of_nonneg_left hi (scalar_pow_nonneg hpos m)

theorem scalar_one_lt_pow {a : K} (ha : 1 < a) {n : Nat} (hn : 0 < n) : 1 < a^n := by
  have h := scalar_pow_mono_exponent (Preorder.le_of_lt ha) hn
  rw [Semiring.pow_one] at h
  exact Preorder.lt_of_lt_of_le ha h

theorem twice_pow_le_sq {a : K} (ha : 3 ≤ a) : 2 * a ≤ a*a - 2 := by
  have h := OrderedRing.mul_nonneg (show 0 ≤ a - 3 by grind) (show 0 ≤ a + 1 by grind)
  grind

theorem negative_trace_mode (roots : HasNonnegSquareRoots K) {A : Mat K} {g : K}
    (hdet : A.det = 1) (hg : 1 < g) (htrace : 2*g ≤ -A.trace) :
    ∃ mu : K, g ≤ mu ∧ ∃ v : K × K, v ≠ (0, 0) ∧ A.act v = Mat.scale (-mu) v := by
  let t := -A.trace
  have ht : 2 ≤ t := by grind
  have hdisc : 0 ≤ t*t - 4 := by
    have h := OrderedRing.mul_nonneg (show 0 ≤ t - 2 by grind) (show 0 ≤ t + 2 by grind)
    grind
  obtain ⟨δ, hδ, hδsq⟩ := roots (t*t - 4) hdisc
  let mu := (t + δ) / 2
  have hmu : g ≤ mu := by grind
  have he : (-mu)*(-mu) - A.trace*(-mu) + A.det = 0 := by grind
  exact ⟨mu, hmu, eigen_of_char (by grind) he⟩

theorem growth_by_elapsed_cells {base mu : K} {budget n cells : Nat}
    (hbase : 1 ≤ base) (hmu : base^n ≤ mu) (hsize : cells ≤ budget*n) (cycles : Nat) :
    base^(cells*cycles) ≤ mu^(budget*cycles) := by
  have hcount : cells*cycles ≤ n*(budget*cycles) := by
    calc
      cells*cycles ≤ (budget*n)*cycles := Nat.mul_le_mul_right cycles hsize
      _ = n*(budget*cycles) := by rw [Nat.mul_comm budget n, Nat.mul_assoc]
  apply Std.le_trans (scalar_pow_mono_exponent hbase hcount)
  rw [scalar_pow_mul]
  exact scalar_pow_le_pow (scalar_pow_nonneg (by grind) n) hmu _

private theorem binaryH_pow_first_column {s : K} (hs : 0 ≤ s) (n : Nat) :
    (31 / 16 : K)^n ≤ ((binaryH s).pow n).a ∧ 0 ≤ ((binaryH s).pow n).c := by
  induction n with
  | zero => simp only [Mat.pow_zero, Semiring.pow_zero, Mat.one]; grind
  | succ n ih =>
    let P := (binaryH s).pow n
    have ha : (0 : K) ≤ P.a := Std.le_trans (scalar_pow_nonneg (by grind) n) ih.1
    have hb : 0 ≤ 5*s/24 := by grind
    have hc := OrderedRing.mul_nonneg hb ih.2
    have hd := OrderedRing.mul_nonneg hb ha
    have he := OrderedRing.mul_nonneg (show (0 : K) ≤ 7/12 by grind) ih.2
    have hf := OrderedRing.mul_le_mul_of_nonneg_left ih.1 (show (0 : K) ≤ 31/16 by grind)
    rw [Mat.pow_succ, Semiring.pow_succ]
    change (31/16 : K)^n * (31/16) ≤ (31/16)*P.a + (5*s/24)*P.c ∧
      0 ≤ (5*s/24)*P.a + (7/12)*P.c
    grind

theorem binaryV_offdiag_bound {s : K} (hs : s * s = 3) (hpos : 0 < s) (n : Nat) :
    (3 : K)^n ≤ (binaryV s n).b - (binaryV s n).c := by
  let P := (binaryH s).pow n
  have hd : P.det = 1 := Mat.det_pow_of_det_one (binaryH_det hs) n
  have hi := Mat.right_inverse_eq_adj hd (Mat.pow_mul_pow_eq_one (Mat.mul_adj (binaryH_det hs)) n)
  have hv : binaryV s n = P.mul ((R s).mul P.adj) := by
    rw [binaryV, hi]
  let b := 3*s/4
  let c := -s/3
  have hb : 1 ≤ b := by
    by_cases h : 1 ≤ b
    · exact h
    · have h' := OrderedRing.mul_nonneg (show 0 ≤ 4/3 - s by grind)
        (show 0 ≤ s + 4/3 by grind)
      grind
  have hc : 0 ≤ -c := by grind
  have hbb : 0 ≤ b := by grind
  have hend : (binaryV s n).b - (binaryV s n).c =
      b*(P.a*P.a) + (-c)*(P.b*P.b) + b*(P.c*P.c) + (-c)*(P.d*P.d) := by
    rw [hv]
    simp only [Mat.mul, Mat.adj, R, b, c]
    grind
  have ha := (binaryH_pow_first_column (Preorder.le_of_lt hpos) n).1
  have hsq : (3 : K)^n ≤ P.a*P.a := by
    let a : K := 31/16
    have h₁ := scalar_pow_le_pow (show (0 : K) ≤ 3 by grind)
      (show (3 : K) ≤ a*a by grind) n
    rw [CommSemiring.mul_pow] at h₁
    have hpos' := scalar_pow_nonneg (show (0 : K) ≤ a by grind) n
    have h₂ := scalar_pow_le_pow hpos' ha 2
    rw [Semiring.pow_two, Semiring.pow_two] at h₂
    exact Std.le_trans h₁ h₂
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hb (OrderedRing.sq_nonneg (a := P.a))
  have h₂ := OrderedRing.mul_nonneg hc (OrderedRing.sq_nonneg (a := P.b))
  have h₃ := OrderedRing.mul_nonneg hbb (OrderedRing.sq_nonneg (a := P.c))
  have h₄ := OrderedRing.mul_nonneg hc (OrderedRing.sq_nonneg (a := P.d))
  rw [hend]
  grind

structure RollSeparation (s base : K) (budget : Nat) (stable unstable : List Cell) : Prop where
  equal_length : stable.length = unstable.length
  elliptic_det : (transfer s stable).det = 1
  elliptic_trace : (transfer s stable).trace = -1
  hyperbolic_det : (transfer s unstable).det = 1
  hyperbolic_trace : (transfer s unstable).trace < -2
  stable_repeat : ∀ cycles : Nat,
    transfer s (List.replicate cycles stable).flatten = (transfer s stable).pow (cycles % 3)
  expanding_mode : ∃ mu : K, 1 < mu ∧ ∃ v : K × K, v ≠ (0, 0) ∧ ∀ cycles : Nat,
    (transfer s (List.replicate cycles unstable).flatten).act v = Mat.scale ((-mu)^cycles) v ∧
      base^(unstable.length*cycles) ≤ mu^(budget*cycles)

theorem separation_of_trace_bounds (roots : HasNonnegSquareRoots K) {s base : K}
    (hs : s*s = 3) {n budget : Nat} {stable unstable : List Cell}
    (hbase : 1 < base) (hn : 0 < n) (hlen : stable.length = unstable.length)
    (hsize : unstable.length ≤ budget*n)
    (hell : (transfer s stable).trace = -1)
    (hell3 : (transfer s stable).pow 3 = Mat.one)
    (htrace : 2*base^n ≤ -(transfer s unstable).trace) :
    RollSeparation s base budget stable unstable := by
  have hdet := det_transfer hs unstable
  have hg := scalar_one_lt_pow hbase hn
  obtain ⟨mu, hmu, v, hv, he⟩ := negative_trace_mode roots hdet hg htrace
  refine ⟨hlen, det_transfer hs stable, hell, hdet, by grind, ?_, ?_⟩
  · intro cycles
    rw [transfer_repeat, pow_mod_of_pow_eq_one hell3]
  · refine ⟨mu, Preorder.lt_of_lt_of_le hg hmu, v, hv, fun cycles => ⟨?_, ?_⟩⟩
    · rw [transfer_repeat, Mat.act_pow_of_eigen he]
    · exact growth_by_elapsed_cells (Preorder.le_of_lt hbase) hmu hsize cycles

end Order

end RollSpectrum.Cells
