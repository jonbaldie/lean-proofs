import Lean

namespace LeanProofs.Results.SkipStepRamp

def cost (d : Nat) : Nat := d / 2 + 2 * (d % 2)

def Admissible (n : Nat) (x : Nat → Nat) : Prop :=
  x 0 = 0 ∧ x n = 0 ∧
  (∀ i, i + 1 ≤ n → x i ≤ x (i + 1) + 2 ∧ x (i + 1) ≤ x i + 2) ∧
  (∀ i, i + 2 ≤ n → x i ≤ x (i + 2) + 1 ∧ x (i + 2) ≤ x i + 1)

def envelope (n i : Nat) : Nat := min (cost i) (cost (n - i))

private theorem cost_one (i : Nat) : cost i ≤ cost (i + 1) + 2 ∧ cost (i + 1) ≤ cost i + 2 := by
  simp only [cost]
  omega

private theorem cost_two (i : Nat) : cost i ≤ cost (i + 2) + 1 ∧ cost (i + 2) ≤ cost i + 1 := by
  simp only [cost]
  omega

private theorem from_zero (n : Nat) (x : Nat → Nat) (h0 : x 0 = 0)
    (h1 : ∀ i, i + 1 ≤ n → x (i + 1) ≤ x i + 2)
    (h2 : ∀ i, i + 2 ≤ n → x (i + 2) ≤ x i + 1) :
    ∀ i, i ≤ n → x i ≤ cost i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    rcases i with _ | _ | i
    · simpa [cost] using Nat.le_of_eq h0
    · have := h1 0 (by omega)
      simp [cost, h0] at *
      omega
    · have prev := ih i (by omega) (by omega)
      have step := h2 i (by omega)
      change x (i + 2) ≤ cost (i + 2)
      have c : cost (i + 2) = cost i + 1 := by
        simp only [cost]
        omega
      omega

theorem pointwise_bound (n : Nat) (x : Nat → Nat) (h : Admissible n x)
    (i : Nat) (hi : i ≤ n) : x i ≤ envelope n i := by
  rcases h with ⟨h0, hn, h1, h2⟩
  have left := from_zero n x h0 (fun j hj => (h1 j hj).2) (fun j hj => (h2 j hj).2) i hi
  let rev : Nat → Nat := fun j => x (n - j)
  have right := from_zero n rev (by simpa [rev] using hn)
    (by
      intro j hj
      have step := (h1 (n - (j + 1)) (by omega)).1
      dsimp [rev]
      have : n - (j + 1) + 1 = n - j := by omega
      rw [this] at step
      exact step)
    (by
      intro j hj
      have step := (h2 (n - (j + 2)) (by omega)).1
      dsimp [rev]
      have : n - (j + 2) + 2 = n - j := by omega
      rw [this] at step
      exact step) (n - i) (by omega)
  dsimp [rev] at right
  have : n - (n - i) = i := by omega
  rw [this] at right
  exact Nat.le_min.mpr ⟨left, right⟩

theorem envelope_admissible (n : Nat) : Admissible n (envelope n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [envelope, cost]
  · simp [envelope, cost]
  · intro i hi
    have a := cost_one i
    have b := cost_one (n - (i + 1))
    have eq : n - (i + 1) + 1 = n - i := by omega
    rw [eq] at b
    simp only [envelope]
    omega
  · intro i hi
    have a := cost_two i
    have b := cost_two (n - (i + 2))
    have eq : n - (i + 2) + 2 = n - i := by omega
    rw [eq] at b
    simp only [envelope]
    omega

theorem simultaneous_maximum (n : Nat) :
    Admissible n (envelope n) ∧ ∀ x, Admissible n x → ∀ i, i ≤ n → x i ≤ envelope n i :=
  ⟨envelope_admissible n, fun x h i hi => pointwise_bound n x h i hi⟩

end LeanProofs.Results.SkipStepRamp
