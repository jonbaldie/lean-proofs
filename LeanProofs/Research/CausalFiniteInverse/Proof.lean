import Lean

namespace LeanProofs.Research.CausalFiniteInverse

def partialSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => partialSum f n + f n

def moment (r : Nat → Int) (n : Nat) : Int :=
  partialSum (fun k => (k : Int) * r k) n

def inverse (r : Nat → Int) (n : Nat) : Int := partialSum (partialSum r) n

theorem inverse_zero (r : Nat → Int) : inverse r 0 = 0 := rfl

theorem inverse_one (r : Nat → Int) : inverse r 1 = 0 := rfl

theorem inverse_slope (r : Nat → Int) (n : Nat) :
    inverse r (n + 1) - inverse r n = partialSum r n := by
  simp [inverse, partialSum]
  omega

theorem inverse_difference (r : Nat → Int) (k : Nat) :
    inverse r (k + 2) - 2 * inverse r (k + 1) + inverse r k = r k := by
  have h := inverse_slope r k
  have h' := inverse_slope r (k + 1)
  simp only [partialSum] at h'
  have he : k + 1 + 1 = k + 2 := by omega
  rw [he] at h'
  omega

theorem inverse_unique (r x : Nat → Int) (h0 : x 0 = 0) (h1 : x 1 = 0)
    (h : ∀ k, x (k + 2) - 2 * x (k + 1) + x k = r k) : x = inverse r := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simpa [inverse, partialSum] using h0
    | succ n =>
      cases n with
      | zero => simpa [inverse, partialSum] using h1
      | succ n =>
        have ih0 := ih n (by omega)
        have ih1 := ih (n + 1) (by omega)
        have hr := h n
        have hi := inverse_difference r n
        have he : n + 1 + 1 = n + 2 := by omega
        rw [he]
        omega

theorem exists_unique_inverse (r : Nat → Int) :
    ∃ x : Nat → Int, (x 0 = 0 ∧ x 1 = 0 ∧
      ∀ k, x (k + 2) - 2 * x (k + 1) + x k = r k) ∧
      ∀ y : Nat → Int, (y 0 = 0 ∧ y 1 = 0 ∧
        ∀ k, y (k + 2) - 2 * y (k + 1) + y k = r k) → y = x := by
  refine ⟨inverse r, ⟨inverse_zero r, inverse_one r, inverse_difference r⟩, ?_⟩
  intro x hx
  exact inverse_unique r x hx.1 hx.2.1 hx.2.2

theorem inverse_formula (r : Nat → Int) (n : Nat) :
    inverse r (n + 1) = (n : Int) * partialSum r n - moment r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hs := inverse_slope r (n + 1)
    simp only [partialSum, moment, Int.natCast_add] at *
    grind

theorem partialSum_tail (r : Nat → Int) (n j : Nat)
    (h : ∀ k, n ≤ k → r k = 0) : partialSum r (n + j) = partialSum r n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ, partialSum, ih, h (n + j) (by omega)]
    simp

theorem inverse_tail (r : Nat → Int) (n j : Nat)
    (h : ∀ k, n ≤ k → r k = 0) :
    inverse r (n + j) = inverse r n + (j : Int) * partialSum r n := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hs := inverse_slope r (n + j)
    have hp := partialSum_tail r n j h
    rw [Nat.add_succ] at *
    simp only [Int.natCast_add] at *
    grind

theorem finite_support_iff (r : Nat → Int) (n : Nat)
    (h : ∀ k, n ≤ k → r k = 0) :
    (∀ k, n ≤ k → inverse r k = 0) ↔
      partialSum r n = 0 ∧ moment r n = 0 := by
  constructor
  · intro hx
    have hn := hx n (by omega)
    have hn1 := hx (n + 1) (by omega)
    have hs := inverse_slope r n
    have hf := inverse_formula r n
    constructor
    · omega
    · have : partialSum r n = 0 := by omega
      rw [this] at hf
      simp at hf
      omega
  · rintro ⟨hs, hm⟩ k hk
    have hn1 := inverse_formula r n
    rw [hs, hm] at hn1
    simp at hn1
    have slope := inverse_slope r n
    rw [hs] at slope
    have hn : inverse r n = 0 := by omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [inverse_tail r n j h, hn, hs]
    simp


theorem solution_finite_support_iff (r x : Nat → Int) (n : Nat)
    (h0 : x 0 = 0) (h1 : x 1 = 0)
    (hd : ∀ k, x (k + 2) - 2 * x (k + 1) + x k = r k)
    (h : ∀ k, n ≤ k → r k = 0) :
    (∀ k, n ≤ k → x k = 0) ↔
      partialSum r n = 0 ∧ moment r n = 0 := by
  rw [inverse_unique r x h0 h1 hd]
  exact finite_support_iff r n h

end LeanProofs.Research.CausalFiniteInverse
