import LeanProofs.Research.RollSpectrum.GuardCells
import LeanProofs.Research.RollSpectrum.WeakCells

/-! The trace character of the two 24-bit RollThree words.
Words are chronological: removing the first bit removes the rightmost factor
of the monodromy. The four coordinates below encode a linear combination of
I, A, B and AB. They need not be unique, even at resonance. -/

namespace RollThree.Character

open Lean.Grind Std RollSpectrum
open Cells (Mat J monodromy)
open GuardCells (guardedRealize)

/-- 000101001000111010110111, in the order of the physical cells. -/
def quietBits : List Bool :=
  [false, false, false, true, false, true, false, false,
   true, false, false, false, true, true, true, false,
   true, false, true, true, false, true, true, true]

/-- 010100110000101011001111, in the order of the physical cells. -/
def growingBits : List Bool :=
  [false, true, false, true, false, false, true, true,
   false, false, false, false, true, false, true, false,
   true, true, false, false, true, true, true, true]

section Character

variable {K : Type u} [CommRing K]

def letter (A B : Mat K) : Bool → Mat K
  | false => A
  | true => B

structure Coords (K : Type u) where
  i : K
  a : K
  b : K
  c : K

def Coords.matrix (p : Coords K) (A B : Mat K) : Mat K :=
  let C := A.mul B
  ⟨p.i + p.a*A.a + p.b*B.a + p.c*C.a, p.a*A.b + p.b*B.b + p.c*C.b,
   p.a*A.c + p.b*B.c + p.c*C.c, p.i + p.a*A.d + p.b*B.d + p.c*C.d⟩

/-- Right multiplication by the matrix of one bit, with tr A = 0. -/
def step (y z : K) (p : Coords K) : Bool → Coords K
  | false => ⟨-p.a + z*p.b - y*p.c, p.i + y*p.b + z*p.c, p.c, -p.b⟩
  | true => ⟨-p.b, -p.c, p.i + y*p.b, p.a + y*p.c⟩

def coordinates (y z : K) : List Bool → Coords K
  | [] => ⟨1, 0, 0, 0⟩
  | bit :: tail => step y z (coordinates y z tail) bit

theorem step_matrix {A B : Mat K} (hA : A.det = 1) (hB : B.det = 1)
    (h₀ : A.trace = 0) (p : Coords K) (bit : Bool) :
    (step B.trace (A.mul B).trace p bit).matrix A B = (p.matrix A B).mul (letter A B bit) := by
  cases bit <;> apply Mat.ext_mat <;>
    simp only [step, Coords.matrix, letter, Mat.det, Mat.trace, Mat.mul] at * <;> grind

theorem monodromy_coordinates {A B : Mat K} (hA : A.det = 1) (hB : B.det = 1)
    (h₀ : A.trace = 0) (w : List Bool) :
    monodromy (letter A B) w = (coordinates B.trace (A.mul B).trace w).matrix A B := by
  induction w with
  | nil =>
    apply Mat.ext_mat <;> simp only [Cells.monodromy_nil, coordinates, Coords.matrix, Mat.one] <;> grind
  | cons bit tail ih => rw [Cells.monodromy_cons, ih, coordinates, step_matrix hA hB h₀]

def Coords.character (p : Coords K) (y z : K) : K := 2*p.i + y*p.b + z*p.c

theorem trace_coordinates {A B : Mat K} (hA : A.det = 1) (hB : B.det = 1)
    (h₀ : A.trace = 0) (w : List Bool) :
    (monodromy (letter A B) w).trace =
      (coordinates B.trace (A.mul B).trace w).character B.trace (A.mul B).trace := by
  rw [monodromy_coordinates hA hB h₀]
  generalize coordinates B.trace (A.mul B).trace w = p
  simp only [Coords.matrix, Coords.character, Mat.trace] at *
  grind

def quietDiscriminant (y z : K) : K := 2 - (y*z*(y^2-1)*(z^2-1))^2

def discriminantGap (y z : K) : K :=
  y^2 * (y^2 + z^2 - 4) * ((y^2-1)*(z^2-1) + 1)^2

private theorem quiet_polynomial (y z : K) :
    (coordinates y z quietBits).character y z = quietDiscriminant y z := by
  simp only [quietBits, coordinates, step, Coords.character, quietDiscriminant]
  grind only

private theorem growing_polynomial (y z : K) :
    (coordinates y z growingBits).character y z = quietDiscriminant y z + discriminantGap y z := by
  simp only [growingBits, coordinates, step, Coords.character, quietDiscriminant, discriminantGap]
  grind only

/-- Both trace polynomials are evaluated on the transfers of the literal words. -/
theorem word_discriminants {A B : Mat K} (hA : A.det = 1) (hB : B.det = 1)
    (h₀ : A.trace = 0) :
    let y := B.trace
    let z := (A.mul B).trace
    let Q := (monodromy (letter A B) quietBits).trace
    let T := (monodromy (letter A B) growingBits).trace
    Q = quietDiscriminant y z ∧ T = Q + discriminantGap y z := by
  dsimp only
  rw [trace_coordinates hA hB h₀, trace_coordinates hA hB h₀,
    quiet_polynomial, growing_polynomial]
  exact ⟨rfl, rfl⟩

/-- At trace one the quiet product itself returns every vector to its start. -/
theorem word_resonance {A B : Mat K} (hA : A.det = 1) (hB : B.det = 1)
    (h₀ : A.trace = 0) (h₁ : B.trace = 1) :
    monodromy (letter A B) quietBits = Mat.one ∧
    (monodromy (letter A B) growingBits).trace = (A.mul B).trace^2 - 1 := by
  have unitCoords (z : K) : coordinates 1 z quietBits = ⟨1, 0, 0, 0⟩ := by
    simp only [quietBits, coordinates, step]
    congr 1 <;> grind only
  obtain ⟨hq, ht⟩ := word_discriminants hA hB h₀
  constructor
  · rw [monodromy_coordinates hA hB h₀, h₁, unitCoords]
    apply Mat.ext_mat <;> simp only [Coords.matrix, Mat.one] <;> grind only
  · rw [ht, hq, h₁]
    simp only [quietDiscriminant, discriminantGap]
    grind only

end Character

section Physical

variable {K : Type u} [Field K]

/-- The passive cells retain their weak-pump matrices. Only the active cell varies. -/
def detunedCell (q : K) (R : Mat K) : Cells.Cell → Mat K
  | .j => J
  | .c => WeakCells.C q
  | .r => R

def sandwich (q : K) (R : Mat K) (n : Nat) : Mat K :=
  ((WeakCells.D q).pow n).mul (R.mul ((WeakCells.Di q).pow n))

theorem macro_transfer (q : K) (R : Mat K) (k n : Nat) (b : Bool) :
    monodromy (detunedCell q R) (GuardCells.guardedMacroWord k n b) =
      letter J (sandwich q R n) b := by
  rw [GuardCells.monodromy_guardedMacroWord _ Cells.J_pow_four]
  cases b with
  | false =>
    rw [Cells.macroWord, Cells.monodromy_replicate]
    change (J : Mat K).pow (4*n + 1) = J
    rw [Mat.pow_succ, Mat.pow_mul, Cells.J_pow_four, Mat.one_pow, Mat.mul_one]
  | true =>
    simp only [Cells.macroWord, Cells.monodromy_append, Cells.monodromy_repeat,
      Cells.monodromy_cons, Cells.monodromy_nil, Mat.one_mul, detunedCell,
      WeakCells.JC, WeakCells.CJ, sandwich, letter]

theorem guarded_transfer (q : K) (R : Mat K) (k n : Nat) (w : List Bool) :
    monodromy (detunedCell q R) (guardedRealize k n w) =
      monodromy (letter J (sandwich q R n)) w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change monodromy _ (GuardCells.guardedMacroWord k n b ++ guardedRealize k n w) = _
    rw [Cells.monodromy_append, Cells.monodromy_cons, ih, macro_transfer]

private theorem diagonal_power (a b : K) (n : Nat) :
    (⟨a, 0, 0, b⟩ : Mat K).pow n = ⟨a^n, 0, 0, b^n⟩ := by
  induction n with
  | zero => simp [Mat.one, Semiring.pow_zero]
  | succ n ih =>
    rw [Mat.pow_succ, ih]
    apply Mat.ext_mat <;> simp only [Mat.mul, Semiring.pow_succ] <;> grind only

/-- Pumping preserves the diagonal and scales the two off-diagonal entries reciprocally. -/
theorem sandwich_entries {q : K} (hq : q ≠ 0) (R : Mat K) (n : Nat) :
    sandwich q R n = ⟨R.a, R.b * q^(2*n), R.c / q^(2*n), R.d⟩ := by
  have hn : q^n ≠ 0 := fun hz => hq (Field.of_pow_eq_zero q n hz)
  rw [sandwich, WeakCells.D, WeakCells.Di, diagonal_power, diagonal_power,
    show (1/q : K) = q⁻¹ by grind, ← Field.inv_pow,
    show 2*n = n+n by omega, Semiring.pow_add]
  apply Mat.ext_mat <;> simp only [Mat.mul] <;> grind [Field.div_eq_mul_inv, Field.inv_mul]

def mixedTrace (q : K) (R : Mat K) (n : Nat) : K :=
  R.c / q^(2*n) - R.b * q^(2*n)

private theorem sandwich_invariants {q : K} (hq : q ≠ 0) {R : Mat K} (hR : R.det = 1)
    (n : Nat) :
    (sandwich q R n).det = 1 ∧ (sandwich q R n).trace = R.trace ∧
    (J.mul (sandwich q R n)).trace = mixedTrace q R n := by
  have hn : q^(2*n) ≠ 0 := fun hz => hq (Field.of_pow_eq_zero q _ hz)
  rw [sandwich_entries hq]
  simp only [Mat.det, Mat.trace, Mat.mul, J, mixedTrace] at *
  exact ⟨by grind [Field.div_eq_mul_inv], trivial, by grind⟩

/-- Exact detuned discriminants on the expanded guarded cell lists, at every
guard length and pump depth. In particular one may take q = WeakCells.q h. -/
theorem guarded_discriminants {q : K} (hq : q ≠ 0) {R : Mat K} (hR : R.det = 1)
    (k n : Nat) :
    let y := R.trace
    let z := mixedTrace q R n
    let Q := (monodromy (detunedCell q R) (guardedRealize k n quietBits)).trace
    let T := (monodromy (detunedCell q R) (guardedRealize k n growingBits)).trace
    Q = quietDiscriminant y z ∧ T = Q + discriminantGap y z := by
  dsimp only
  rw [guarded_transfer, guarded_transfer]
  obtain ⟨hd, hy, hz⟩ := sandwich_invariants hq hR n
  have hj : (J : Mat K).det = 1 := by simp only [J, Mat.det]; grind
  have hx : (J : Mat K).trace = 0 := by simp only [J, Mat.trace]; grind
  simpa only [hy, hz] using word_discriminants hj hd hx

theorem guarded_resonance {q : K} (hq : q ≠ 0) {R : Mat K} (hR : R.det = 1)
    (h₁ : R.trace = 1) (k n : Nat) :
    monodromy (detunedCell q R) (guardedRealize k n quietBits) = Mat.one ∧
    (monodromy (detunedCell q R) (guardedRealize k n growingBits)).trace =
      mixedTrace q R n ^ 2 - 1 := by
  rw [guarded_transfer, guarded_transfer]
  obtain ⟨hd, hy, hz⟩ := sandwich_invariants hq hR n
  have hj : (J : Mat K).det = 1 := by simp only [J, Mat.det]; grind
  have hx : (J : Mat K).trace = 0 := by simp only [J, Mat.trace]; grind
  simpa only [hz] using word_resonance hj hd hx (hy.trans h₁)

end Physical

section Ordered

variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K]

open OrderedRing

private theorem square_band (t : K) : (-2 ≤ 2 - t^2 ∧ 2 - t^2 ≤ 2) ↔ (-2 ≤ t ∧ t ≤ 2) := by
  have hn : 0 ≤ t^2 := sq_nonneg
  constructor
  · intro ⟨h, _⟩
    constructor
    · apply Classical.byContradiction
      intro h'
      have h₁ : 0 < -2-t := by grind
      have h₂ : 0 < 2-t := by grind
      have := mul_pos h₁ h₂
      grind
    · apply Classical.byContradiction
      intro h'
      have h₁ : 0 < t-2 := by grind
      have h₂ : 0 < t+2 := by grind
      have := mul_pos h₁ h₂
      grind
  · intro ⟨h₁, h₂⟩
    have := mul_nonneg (show 0 ≤ 2-t by grind) (show 0 ≤ 2+t by grind)
    grind

/-- Sharp closed discriminant band for the quiet word. The signed detuning
y(y²−1) is multiplied by the cubic z³−z; equality at either endpoint
gives trace −2. No division is needed at z = 0 or z = ±1. -/
theorem quiet_cubic_band {A B : Mat K} (hA : A.det = 1) (hB : B.det = 1)
    (h₀ : A.trace = 0) :
    let y := B.trace
    let z := (A.mul B).trace
    let Q := (monodromy (letter A B) quietBits).trace
    let t := y * (y^2 - 1) * (z^3 - z)
    (-2 ≤ Q ∧ Q ≤ 2 ↔ -2 ≤ t ∧ t ≤ 2) ∧ (Q = -2 ↔ t = -2 ∨ t = 2) := by
  dsimp only
  rw [(word_discriminants hA hB h₀).1]
  generalize B.trace = y
  generalize (A.mul B).trace = z
  let t := y * (y^2 - 1) * (z^3 - z)
  have he : quietDiscriminant y z = 2 - t^2 := by
    simp only [quietDiscriminant, t]
    grind only
  rw [he]
  refine ⟨square_band t, ?_⟩
  change 2 - t^2 = -2 ↔ t = -2 ∨ t = 2
  constructor
  · intro h
    have hp : (t + 2)*(t - 2) = 0 := by grind
    rcases Field.of_mul_eq_zero hp with hl | hr
    · exact Or.inl (by grind)
    · exact Or.inr (by grind)
  · rintro (h | h) <;> rw [h] <;> grind

/-- A detuned oscillator cell with unit-circle phase (c,s) and the original
weak C/J pump. All quantities on the right are phase and frequency data. -/
theorem oscillator_discriminants (h k n : Nat) {r c s : K} (hr : 0 < r)
    (hphase : c^2 + s^2 = 1) :
    let q := (WeakCells.q h : K)
    let R := Cells.oscillatorStep r c s
    let y := 2*c
    let z := -s * (q^(2*n)/r + r/q^(2*n))
    let Q := (monodromy (detunedCell q R) (guardedRealize k n quietBits)).trace
    let T := (monodromy (detunedCell q R) (guardedRealize k n growingBits)).trace
    Q = quietDiscriminant y z ∧ T = Q + discriminantGap y z := by
  have hq : (WeakCells.q h : K) ≠ 0 := by have := (WeakCells.ratio_order (K := K) h).2.2; grind
  have hr₀ := Preorder.ne_of_gt hr
  let R := Cells.oscillatorStep r c s
  have hd : R.det = 1 := by
    simp only [R, Cells.oscillatorStep, Mat.det]
    grind [Field.div_eq_mul_inv]
  have hy : R.trace = 2*c := by simp only [R, Cells.oscillatorStep, Mat.trace]; grind only
  have hz : mixedTrace (WeakCells.q h) R n =
      -s * ((WeakCells.q h)^(2*n)/r + r/(WeakCells.q h)^(2*n)) := by
    simp only [mixedTrace, R, Cells.oscillatorStep, Field.div_eq_mul_inv]
    grind only
  simpa only [hy, hz] using guarded_discriminants hq hd k n

end Ordered
end RollThree.Character
