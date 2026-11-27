import LeanProofs.Research.RollSpectrum.RollCells

namespace RollSpectrum.Cells

open Lean.Grind Std

section

variable {K : Type u} [Field K]

def binaryH (s : K) : Mat K := ⟨31 / 16, 5 * s / 24, 5 * s / 24, 7 / 12⟩

def binaryV (s : K) (n : Nat) : Mat K :=
  ((binaryH s).pow n).mul ((R s).mul ((binaryH s).adj.pow n))

def binaryTransferMacro (s : K) (n : Nat) : Bool → Mat K
  | false => J
  | true => binaryV s n

private def forward : List Cell := [.j, .r, .r, .j, .r]
private def backward : List Cell := [.r, .r, .j, .r, .j]
private def neutral : List Cell := [.r, .r, .r, .j, .j]

def binaryMacroWord (n : Nat) : Bool → List Cell
  | false => (List.replicate (2 * n) neutral).flatten ++ [.j]
  | true => (List.replicate n backward).flatten ++ [.r] ++ (List.replicate n forward).flatten

def binaryRealize (n : Nat) (word : List Bool) : List Cell := word.flatMap (binaryMacroWord n)

@[simp] theorem binaryMacroWord_length (n : Nat) (b : Bool) :
    (binaryMacroWord n b).length = 10 * n + 1 := by
  cases b <;> simp [binaryMacroWord, forward, backward, neutral] <;> omega

@[simp] theorem binaryRealize_length (n : Nat) (word : List Bool) :
    (binaryRealize n word).length = word.length * (10 * n + 1) := by
  induction word with
  | nil => simp [binaryRealize]
  | cons b word ih =>
    change (binaryMacroWord n b ++ binaryRealize n word).length = _
    simp only [List.length_append, binaryMacroWord_length, ih, List.length_cons, Nat.succ_mul]
    exact Nat.add_comm ..

theorem binaryMacroWord_alphabet (n : Nat) (b : Bool) {cell : Cell}
    (h : cell ∈ binaryMacroWord n b) : cell = .j ∨ cell = .r := by
  cases cell with
  | j => exact Or.inl rfl
  | r => exact Or.inr rfl
  | c =>
    have absent {word : List Cell} (hw : Cell.c ∉ word) (m : Nat) :
        Cell.c ∉ (List.replicate m word).flatten := by
      intro hm
      obtain ⟨xs, hxs, hc⟩ := List.mem_flatten.mp hm
      rw [(List.mem_replicate.mp hxs).2] at hc
      exact hw hc
    have hn := absent (word := neutral) (by decide) (2 * n)
    have hf := absent (word := forward) (by decide) n
    have hb := absent (word := backward) (by decide) n
    cases b <;> simp [binaryMacroWord, hn, hf, hb] at h

theorem binaryRealize_alphabet (n : Nat) (word : List Bool) {cell : Cell}
    (h : cell ∈ binaryRealize n word) : cell = .j ∨ cell = .r := by
  obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp h
  exact binaryMacroWord_alphabet n b hb

variable [IsCharP K 0]

theorem binaryH_det {s : K} (hs : s * s = 3) : (binaryH s).det = 1 := by
  simp only [binaryH, Mat.det]
  grind

private theorem transfer_forward {s : K} (hs : s * s = 3) :
    transfer s forward = binaryH s := by
  simp only [transfer, forward, monodromy_cons, monodromy_nil, cellMatrix, Mat.one_mul]
  rw [Mat.mul_assoc ((R s).mul J) (R s) (R s), R_sq hs]
  apply Mat.ext_mat <;> simp only [Mat.mul, J, R, binaryH] <;> grind

private theorem transfer_backward {s : K} (hs : s * s = 3) :
    transfer s backward = (binaryH s).adj := by
  simp only [transfer, backward, monodromy_cons, monodromy_nil, cellMatrix, Mat.one_mul]
  rw [Mat.mul_assoc (((J : Mat K).mul (R s)).mul J) (R s) (R s), R_sq hs]
  apply Mat.ext_mat <;> simp only [Mat.mul, Mat.adj, J, R, binaryH] <;> grind

private theorem transfer_neutral {s : K} (hs : s * s = 3) : transfer s neutral = Mat.one := by
  simp only [transfer, neutral, monodromy_cons, monodromy_nil, cellMatrix, Mat.one_mul,
    Mat.mul_assoc, J_sq]
  have h : (R s).mul ((R s).mul (R s)) = (Mat.one : Mat K).neg := by
    simpa only [Mat.pow_succ, Mat.pow_zero, Mat.mul_one] using R_cube hs
  rw [h]
  simp

theorem binaryV_cube {s : K} (hs : s * s = 3) (n : Nat) :
    (binaryV s n).pow 3 = (Mat.one : Mat K).neg := by
  have h₁ := Mat.pow_mul_pow_eq_one (Mat.mul_adj (binaryH_det hs)) n
  have h₂ := Mat.pow_mul_pow_eq_one (Mat.adj_mul (binaryH_det hs)) n
  rw [binaryV, Mat.conjugate_pow h₁ h₂, R_cube hs, Mat.neg_mul, Mat.one_mul, Mat.mul_neg, h₁]

theorem transfer_binaryMacroWord {s : K} (hs : s * s = 3) (n : Nat) (b : Bool) :
    transfer s (binaryMacroWord n b) = binaryTransferMacro s n b := by
  cases b with
  | false =>
    simp only [transfer, binaryMacroWord, binaryTransferMacro, monodromy_append,
      monodromy_repeat, monodromy_singleton, cellMatrix]
    rw [← transfer, transfer_neutral hs, Mat.one_pow, Mat.mul_one]
  | true =>
    simp only [transfer, binaryMacroWord, binaryTransferMacro, monodromy_append,
      monodromy_repeat, monodromy_singleton, cellMatrix]
    rw [← transfer, ← transfer, transfer_backward hs, transfer_forward hs, binaryV]

theorem transfer_binaryRealize {s : K} (hs : s * s = 3) (n : Nat) (word : List Bool) :
    transfer s (binaryRealize n word) = monodromy (binaryTransferMacro s n) word := by
  induction word with
  | nil => rfl
  | cons b word ih =>
    change monodromy (cellMatrix s) (binaryMacroWord n b ++ binaryRealize n word) = _
    rw [monodromy_append, monodromy_cons, ← transfer, ← transfer, ih, transfer_binaryMacroWord hs]

theorem binaryV_det {s : K} (hs : s * s = 3) (n : Nat) :
    (binaryV s n).det = 1 := by
  change (binaryTransferMacro s n true).det = 1
  rw [← transfer_binaryMacroWord hs]
  exact det_transfer hs _

theorem binaryV_trace {s : K} (hs : s * s = 3) (n : Nat) :
    (binaryV s n).trace = 1 := by
  have h := Mat.pow_mul_pow_eq_one (Mat.adj_mul (binaryH_det hs)) n
  rw [binaryV, Mat.trace_conjugate _ _ _ h]
  simp only [R, Mat.trace]
  grind

end

end RollSpectrum.Cells
