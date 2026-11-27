import Lean

namespace RollSpectrum.Cells

open Lean.Grind Std

structure Mat (K : Type u) where
  a : K
  b : K
  c : K
  d : K

namespace Mat

variable {K : Type u} [CommRing K]

def one : Mat K := ⟨1, 0, 0, 1⟩

def neg (A : Mat K) : Mat K := ⟨-A.a, -A.b, -A.c, -A.d⟩

def mul (A B : Mat K) : Mat K :=
  ⟨A.a * B.a + A.b * B.c, A.a * B.b + A.b * B.d,
   A.c * B.a + A.d * B.c, A.c * B.b + A.d * B.d⟩

def det (A : Mat K) : K := A.a * A.d - A.b * A.c

def trace (A : Mat K) : K := A.a + A.d

def adj (A : Mat K) : Mat K := ⟨A.d, -A.b, -A.c, A.a⟩

def act (A : Mat K) (v : K × K) : K × K :=
  ⟨A.a * v.1 + A.b * v.2, A.c * v.1 + A.d * v.2⟩

def scale (x : K) (v : K × K) : K × K := ⟨x * v.1, x * v.2⟩

def pow (A : Mat K) : Nat → Mat K
  | 0 => one
  | n + 1 => A.mul (A.pow n)

omit [CommRing K] in
theorem ext_mat {A B : Mat K}
    (ha : A.a = B.a) (hb : A.b = B.b) (hc : A.c = B.c) (hd : A.d = B.d) : A = B := by
  cases A
  cases B
  congr

@[simp] theorem one_mul (A : Mat K) : one.mul A = A := by
  apply ext_mat <;> simp only [mul, one] <;> grind

@[simp] theorem mul_one (A : Mat K) : A.mul one = A := by
  apply ext_mat <;> simp only [mul, one] <;> grind

theorem mul_assoc (A B C : Mat K) : (A.mul B).mul C = A.mul (B.mul C) := by
  apply ext_mat <;> simp only [mul] <;> grind

@[simp] theorem neg_neg (A : Mat K) : A.neg.neg = A := by
  apply ext_mat <;> simp only [neg] <;> grind

@[simp] theorem neg_mul (A B : Mat K) : A.neg.mul B = (A.mul B).neg := by
  apply ext_mat <;> simp only [mul, neg] <;> grind

@[simp] theorem mul_neg (A B : Mat K) : A.mul B.neg = (A.mul B).neg := by
  apply ext_mat <;> simp only [mul, neg] <;> grind

@[simp] theorem pow_zero (A : Mat K) : A.pow 0 = one := rfl

theorem pow_succ (A : Mat K) (n : Nat) : A.pow (n + 1) = A.mul (A.pow n) := rfl

@[simp] theorem pow_one (A : Mat K) : A.pow 1 = A := mul_one A

theorem pow_add (A : Mat K) (m n : Nat) : A.pow (m + n) = (A.pow m).mul (A.pow n) := by
  induction m with
  | zero => rw [Nat.zero_add, pow_zero, one_mul]
  | succ m ih => rw [Nat.succ_add, pow_succ, pow_succ, ih, mul_assoc]

theorem pow_mul (A : Mat K) (m n : Nat) : A.pow (m * n) = (A.pow m).pow n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, Nat.add_comm, pow_add, ih, pow_succ]

@[simp] theorem one_pow (n : Nat) : (one : Mat K).pow n = one := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih, one_mul]

theorem pow_mul_pow_eq_one {A B : Mat K} (h : A.mul B = one) (n : Nat) :
    (A.pow n).mul (B.pow n) = one := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Mat.pow_succ A, Mat.pow_add B n 1, Mat.pow_one,
      Mat.mul_assoc, ← Mat.mul_assoc (A.pow n), ih, Mat.one_mul, h]

theorem conjugate_pow {A B : Mat K} (h₁ : A.mul B = one) (h₂ : B.mul A = one)
    (M : Mat K) (n : Nat) : (A.mul (M.mul B)).pow n = A.mul ((M.pow n).mul B) := by
  induction n with
  | zero => simpa using h₁.symm
  | succ n ih =>
    rw [Mat.pow_succ, Mat.pow_succ, ih]
    simp only [Mat.mul_assoc]
    rw [← Mat.mul_assoc B A, h₂, Mat.one_mul]

@[simp] theorem det_one : (one : Mat K).det = 1 := by
  simp only [one, det]
  grind

@[simp] theorem det_mul (A B : Mat K) : (A.mul B).det = A.det * B.det := by
  simp only [mul, det]
  grind

@[simp] theorem det_neg (A : Mat K) : A.neg.det = A.det := by
  simp only [det, neg]
  grind

theorem det_pow_of_det_one {A : Mat K} (h : A.det = 1) (n : Nat) :
    (A.pow n).det = 1 := by
  induction n with
  | zero => exact det_one
  | succ n ih => rw [pow_succ, det_mul, h, ih, Semiring.one_mul]

theorem mul_adj {A : Mat K} (h : A.det = 1) : A.mul A.adj = one := by
  apply ext_mat <;> simp only [mul, adj, det, one] at h ⊢ <;> grind

theorem adj_mul {A : Mat K} (h : A.det = 1) : A.adj.mul A = one := by
  apply ext_mat <;> simp only [mul, adj, det, one] at h ⊢ <;> grind

theorem right_inverse_eq_adj {A B : Mat K} (h : A.det = 1) (hAB : A.mul B = one) :
    B = A.adj := by
  calc
    B = (A.adj.mul A).mul B := by rw [adj_mul h, one_mul]
    _ = A.adj := by rw [mul_assoc, hAB, mul_one]

theorem trace_mul_comm (A B : Mat K) : (A.mul B).trace = (B.mul A).trace := by
  simp only [trace, mul]
  grind

theorem trace_conjugate (A X B : Mat K) (h : B.mul A = one) :
    (A.mul (X.mul B)).trace = X.trace := by
  rw [trace_mul_comm A, mul_assoc, h, mul_one]

@[simp] theorem trace_neg (A : Mat K) : A.neg.trace = -A.trace := by
  simp only [trace, neg]
  grind

theorem trace_mul_self (A : Mat K) : (A.mul A).trace = A.trace * A.trace - 2 * A.det := by
  simp only [trace, mul, det]
  grind

@[simp] theorem act_one (v : K × K) : (one : Mat K).act v = v := by
  apply Prod.ext <;> simp only [act, one] <;> grind

theorem act_mul (A B : Mat K) (v : K × K) : (A.mul B).act v = A.act (B.act v) := by
  apply Prod.ext <;> simp only [act, mul] <;> grind

theorem act_scale (A : Mat K) (x : K) (v : K × K) :
    A.act (scale x v) = scale x (A.act v) := by
  apply Prod.ext <;> simp only [act, scale] <;> grind

theorem act_pow_of_eigen {A : Mat K} {v : K × K} {x : K} (h : A.act v = scale x v)
    (n : Nat) : (A.pow n).act v = scale (x ^ n) v := by
  induction n with
  | zero => simp [scale, Semiring.pow_zero, Semiring.one_mul]
  | succ n ih =>
    rw [pow_succ, act_mul, ih, act_scale, h, Semiring.pow_succ]
    apply Prod.ext <;> simp only [scale] <;> grind

end Mat

end RollSpectrum.Cells
