import LeanProofs.Research.RollSpectrum.CellMatrix

namespace RollSpectrum.Cells

open Lean.Grind Std

inductive Cell where
  | j
  | c
  | r
  deriving DecidableEq, Repr

section

variable {K : Type u} [Field K]

def J : Mat K := ⟨0, 1, -1, 0⟩
def C : Mat K := ⟨0, -(1 / 3), 3, 0⟩
def R (s : K) : Mat K := ⟨1 / 2, 3 * s / 4, -s / 3, 1 / 2⟩
def D : Mat K := ⟨3, 0, 0, 1 / 3⟩
def Di : Mat K := ⟨1 / 3, 0, 0, 3⟩

def V (s : K) (n : Nat) : Mat K :=
  ((D : Mat K).pow n).mul ((R s).mul ((Di : Mat K).pow n))

def cellMatrix (s : K) : Cell → Mat K
  | .j => J
  | .c => C
  | .r => R s

def frequency : Cell → K
  | .j => 1
  | .c => 3
  | .r => 2 / 3

def stiffness (cell : Cell) : K := (frequency cell : K) ^ 2

def phaseCos : Cell → K
  | .j => 0
  | .c => 0
  | .r => 1 / 2

def phaseSin (s : K) : Cell → K
  | .j => 1
  | .c => -1
  | .r => s / 2

def oscillatorStep (ω cosPhase sinPhase : K) : Mat K :=
  ⟨cosPhase, sinPhase / ω, -ω * sinPhase, cosPhase⟩

variable [IsCharP K 0]

def physicalFrequency (ω₀ : K) (cell : Cell) : K := ω₀ * frequency cell

def physicalStiffness (ω₀ : K) (cell : Cell) : K := (physicalFrequency ω₀ cell)^2

def cellDuration (pi ω₀ : K) : K := pi / (2 * ω₀)

theorem physical_phase {ω₀ : K} (hω : ω₀ ≠ 0) (pi : K) (cell : Cell) :
    physicalFrequency ω₀ cell * cellDuration pi ω₀ = frequency cell * (pi / 2) := by
  have h := Field.mul_inv_cancel hω
  simp only [physicalFrequency, cellDuration, Field.div_eq_mul_inv, Field.inv_mul]
  grind

theorem cellMatrix_eq_oscillatorStep (s : K) (cell : Cell) :
    cellMatrix s cell = oscillatorStep (frequency cell) (phaseCos cell) (phaseSin s cell) := by
  cases cell <;> apply Mat.ext_mat <;>
    simp only [cellMatrix, oscillatorStep, frequency, phaseCos, phaseSin, J, C, R] <;> grind

omit [IsCharP K 0] in
theorem J_sq : (J : Mat K).mul J = (Mat.one : Mat K).neg := by
  apply Mat.ext_mat <;> simp only [J, Mat.mul, Mat.neg, Mat.one] <;> grind

omit [IsCharP K 0] in
theorem J_pow_four : (J : Mat K).pow 4 = Mat.one := by
  rw [show (4 : Nat) = 2 + 2 by decide, Mat.pow_add]
  have h : (J : Mat K).pow 2 = (Mat.one : Mat K).neg := by
    rw [Mat.pow_succ, Mat.pow_one, J_sq]
  rw [h, Mat.neg_mul, Mat.mul_neg, Mat.neg_neg, Mat.one_mul]

omit [IsCharP K 0] in
theorem JC : (J : Mat K).mul C = D := by
  apply Mat.ext_mat <;> simp only [J, C, D, Mat.mul] <;> grind

omit [IsCharP K 0] in
theorem CJ : (C : Mat K).mul J = Di := by
  apply Mat.ext_mat <;> simp only [J, C, Di, Mat.mul] <;> grind

theorem D_mul_Di : (D : Mat K).mul Di = Mat.one := by
  apply Mat.ext_mat <;> simp only [D, Di, Mat.mul, Mat.one] <;> grind

theorem Di_mul_D : (Di : Mat K).mul D = Mat.one := by
  apply Mat.ext_mat <;> simp only [D, Di, Mat.mul, Mat.one] <;> grind

theorem det_cellMatrix {s : K} (hs : s * s = 3) (cell : Cell) :
    (cellMatrix s cell).det = 1 := by
  cases cell <;> simp only [cellMatrix, J, C, R, Mat.det] <;> grind

theorem R_sq {s : K} (hs : s * s = 3) :
    (R s).mul (R s) = ⟨-(1 / 2), (R s).b, (R s).c, -(1 / 2)⟩ := by
  apply Mat.ext_mat <;> simp only [R, Mat.mul] <;> grind

theorem R_cube {s : K} (hs : s * s = 3) : (R s).pow 3 = (Mat.one : Mat K).neg := by
  rw [Mat.pow_succ, Mat.pow_succ, Mat.pow_one, R_sq hs]
  apply Mat.ext_mat <;> simp only [R, Mat.mul, Mat.neg, Mat.one] <;> grind

theorem V_cube {s : K} (hs : s * s = 3) (n : Nat) :
    (V s n).pow 3 = (Mat.one : Mat K).neg := by
  have h₁ := Mat.pow_mul_pow_eq_one (D_mul_Di (K := K)) n
  have h₂ := Mat.pow_mul_pow_eq_one (Di_mul_D (K := K)) n
  rw [V, Mat.conjugate_pow h₁ h₂, R_cube hs, Mat.neg_mul, Mat.one_mul, Mat.mul_neg, h₁]

theorem V_closed (s : K) (n : Nat) :
    V s n = ⟨1 / 2, (3 * s / 4) * (9 : K)^n, (-s / 3) * (1 / 9 : K)^n, 1 / 2⟩ := by
  induction n with
  | zero =>
    simp only [V, Mat.pow_zero, Mat.one_mul, Mat.mul_one, Semiring.pow_zero, Semiring.mul_one]
    rfl
  | succ n ih =>
    have h : V s (n + 1) = D.mul ((V s n).mul Di) := by
      simp only [V, Mat.pow_succ D, Mat.pow_add Di n 1,
        Mat.pow_one, Mat.mul_assoc]
    rw [h, ih]
    apply Mat.ext_mat <;> simp only [D, Di, Mat.mul, Semiring.pow_succ] <;> grind

end

section

variable {K : Type u} [CommRing K] {α : Type v}

def monodromy (f : α → Mat K) : List α → Mat K
  | [] => Mat.one
  | a :: rest => (monodromy f rest).mul (f a)

@[simp] theorem monodromy_nil (f : α → Mat K) : monodromy f [] = Mat.one := rfl

theorem monodromy_cons (f : α → Mat K) (a : α) (rest : List α) :
    monodromy f (a :: rest) = (monodromy f rest).mul (f a) := rfl

@[simp] theorem monodromy_singleton (f : α → Mat K) (a : α) : monodromy f [a] = f a :=
  Mat.one_mul _

theorem monodromy_append (f : α → Mat K) (xs ys : List α) :
    monodromy f (xs ++ ys) = (monodromy f ys).mul (monodromy f xs) := by
  induction xs with
  | nil => simp
  | cons a xs ih => rw [List.cons_append, monodromy_cons, ih, monodromy_cons, Mat.mul_assoc]

theorem monodromy_replicate (f : α → Mat K) (a : α) (n : Nat) :
    monodromy f (List.replicate n a) = (f a).pow n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ', monodromy_append, monodromy_singleton, ih, Mat.pow_succ]

theorem monodromy_repeat (f : α → Mat K) (word : List α) (cycles : Nat) :
    monodromy f (List.replicate cycles word).flatten = (monodromy f word).pow cycles := by
  induction cycles with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton, monodromy_append, ih,
      Mat.pow_succ]

theorem det_monodromy (f : α → Mat K) (h : ∀ a, (f a).det = 1) (word : List α) :
    (monodromy f word).det = 1 := by
  induction word with
  | nil => exact Mat.det_one
  | cons a xs ih => rw [monodromy_cons, Mat.det_mul, h, ih, Semiring.one_mul]

end

section

variable {K : Type u} [Field K]

def transfer (s : K) (word : List Cell) : Mat K := monodromy (cellMatrix s) word

def macroWord (n : Nat) : Bool → List Cell
  | false => List.replicate (4 * n + 1) .j
  | true =>
    (List.replicate n [.j, .c]).flatten ++ [.r] ++ (List.replicate n [.c, .j]).flatten

def realize (n : Nat) (word : List Bool) : List Cell := word.flatMap (macroWord n)

def transferMacro (s : K) (n : Nat) : Bool → Mat K
  | false => J
  | true => V s n

@[simp] theorem macroWord_length (n : Nat) (b : Bool) :
    (macroWord n b).length = 4 * n + 1 := by
  cases b with
  | false => simp [macroWord]
  | true => simp [macroWord] <;> omega

@[simp] theorem realize_length (n : Nat) (word : List Bool) :
    (realize n word).length = word.length * (4 * n + 1) := by
  induction word with
  | nil => simp [realize]
  | cons b word ih =>
    change (macroWord n b ++ realize n word).length = _
    simp only [List.length_append, macroWord_length, ih, List.length_cons, Nat.succ_mul]
    exact Nat.add_comm ..

theorem transfer_macroWord (s : K) (n : Nat) (b : Bool) :
    transfer s (macroWord n b) = transferMacro s n b := by
  cases b with
  | false =>
    rw [transfer, macroWord, transferMacro, monodromy_replicate, cellMatrix,
      Mat.pow_succ, Mat.pow_mul, J_pow_four, Mat.one_pow, Mat.mul_one]
  | true =>
    simp only [transfer, macroWord, transferMacro, monodromy_append, monodromy_repeat,
      monodromy_cons, monodromy_nil, Mat.one_mul, cellMatrix, JC, CJ, V]

theorem transfer_realize (s : K) (n : Nat) (word : List Bool) :
    transfer s (realize n word) = monodromy (transferMacro s n) word := by
  induction word with
  | nil => rfl
  | cons b word ih =>
    change monodromy (cellMatrix s) (macroWord n b ++ realize n word) = _
    rw [monodromy_append, monodromy_cons, ← transfer, ← transfer, ih, transfer_macroWord]

theorem transfer_repeat (s : K) (word : List Cell) (cycles : Nat) :
    transfer s (List.replicate cycles word).flatten = (transfer s word).pow cycles :=
  monodromy_repeat _ _ _

theorem det_transfer [IsCharP K 0] {s : K} (hs : s * s = 3) (word : List Cell) :
    (transfer s word).det = 1 :=
  det_monodromy _ (det_cellMatrix hs) _

end

end RollSpectrum.Cells
