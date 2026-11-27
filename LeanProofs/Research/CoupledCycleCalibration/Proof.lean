import Lean

namespace LeanProofs.Research.CoupledCycleCalibration

def sum (r : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => sum r k + r k

def moment (r : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => moment r k + (k : Int) * r k

def path (r : Nat → Int) (v : Int) : Nat → Int
  | 0 => 0
  | k + 1 => path r v k + (v + sum r k)

theorem path_slope (r : Nat → Int) (v : Int) (k : Nat) :
    path r v (k + 1) - path r v k = v + sum r k := by
  simp [path]
  omega

theorem path_position (r : Nat → Int) (v : Int) (k : Nat) :
    path r v k = (k : Int) * v + ((k : Int) - 1) * sum r k - moment r k := by
  induction k with
  | zero => simp [path, sum, moment]
  | succ k ih =>
    simp only [path, sum, moment, Int.natCast_succ] at *
    grind

def Fits (r : Nat → Int) (n : Nat) (x : Nat → Int) (v : Int) : Prop :=
  x 0 = 0 ∧ x 1 = v ∧
  (∀ k, k < n → x (k + 2) - 2 * x (k + 1) + x k = r k) ∧
  x n = x 0 ∧ x (n + 1) = x 1

theorem path_residual (r : Nat → Int) (v : Int) (k : Nat) :
    path r v (k + 2) - 2 * path r v (k + 1) + path r v k = r k := by
  have h₁ := path_slope r v k
  have h₂ := path_slope r v (k + 1)
  simp only [sum] at h₂
  have he : k + 1 + 1 = k + 2 := by omega
  rw [he] at h₂
  omega

theorem fits_eq_path (r : Nat → Int) (n : Nat) (x : Nat → Int) (v : Int)
    (h : Fits r n x v) : ∀ k, k ≤ n + 1 → x k = path r v k := by
  have h0 : x 0 = path r v 0 := by simpa [path] using h.1
  have h1 : x 1 = path r v 1 := by simpa [path, sum] using h.2.1
  have pair : ∀ k, k + 1 ≤ n + 1 →
      x k = path r v k ∧ x (k + 1) = path r v (k + 1) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨h0, h1⟩
    | succ k ih =>
      intro hk
      have prev := ih (by omega)
      have a := h.2.2.1 k (by omega)
      have b := path_residual r v k
      have he : k + 1 + 1 = k + 2 := by omega
      constructor
      · exact prev.2
      · rw [he]
        omega
  intro k hk
  by_cases hkn : k ≤ n
  · exact (pair k (by omega)).1
  · have hkn1 : k = n + 1 := by omega
    subst k
    exact (pair n (by omega)).2

theorem fits_iff (r : Nat → Int) (n : Nat) (v : Int) :
    (∃ x, Fits r n x v) ↔ sum r n = 0 ∧ (n : Int) * v = moment r n := by
  constructor
  · rintro ⟨x, h⟩
    have hn := fits_eq_path r n x v h n (by omega)
    have hn1 := fits_eq_path r n x v h (n + 1) (by omega)
    have hs := path_slope r v n
    have hp := path_position r v n
    have hx0 := h.1
    have hx1 := h.2.1
    have hc0 := h.2.2.2.1
    have hc1 := h.2.2.2.2
    have hz : sum r n = 0 := by omega
    constructor
    · exact hz
    · rw [hz] at hp
      simp at hp
      omega
  · rintro ⟨hs, hm⟩
    refine ⟨path r v, ?_⟩
    have hp := path_position r v n
    have hd := path_slope r v n
    rw [hs] at hp hd
    simp at hp hd
    have hn : path r v n = 0 := by omega
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · simp [path, sum]
    · intro k _; exact path_residual r v k
    · simpa [path] using hn
    · simp only [path, sum] at ⊢
      omega

theorem coupled_solvability (r s : Nat → Int) (n m : Nat) :
    (∃ x y v, Fits r n x v ∧ Fits s m y v) ↔
      sum r n = 0 ∧ sum s m = 0 ∧
        ∃ v : Int, (n : Int) * v = moment r n ∧ (m : Int) * v = moment s m := by
  constructor
  · rintro ⟨x, y, v, hx, hy⟩
    have a := (fits_iff r n v).mp ⟨x, hx⟩
    have b := (fits_iff s m v).mp ⟨y, hy⟩
    exact ⟨a.1, b.1, v, a.2, b.2⟩
  · rintro ⟨hr, hs, v, hv, hw⟩
    obtain ⟨x, hx⟩ := (fits_iff r n v).mpr ⟨hr, hv⟩
    obtain ⟨y, hy⟩ := (fits_iff s m v).mpr ⟨hs, hw⟩
    exact ⟨x, y, v, hx, hy⟩

theorem coupled_divisibility_criterion (r s : Nat → Int) (n m : Nat) (hn : 0 < n) :
    (∃ x y v, Fits r n x v ∧ Fits s m y v) ↔
      sum r n = 0 ∧ sum s m = 0 ∧
      (n : Int) ∣ moment r n ∧
      (m : Int) * moment r n = (n : Int) * moment s m := by
  rw [coupled_solvability]
  constructor
  · rintro ⟨hr, hs, v, hv, hw⟩
    refine ⟨hr, hs, ⟨v, hv.symm⟩, ?_⟩
    rw [← hv, ← hw]
    grind
  · rintro ⟨hr, hs, ⟨v, hv⟩, hc⟩
    refine ⟨hr, hs, v, hv.symm, ?_⟩
    have hnonzero : (n : Int) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
    apply (Int.mul_eq_mul_left_iff hnonzero).mp
    rw [← hc, hv]
    grind

end LeanProofs.Research.CoupledCycleCalibration
