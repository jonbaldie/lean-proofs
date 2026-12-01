import LeanProofs.Research.SevenReadingStability.IntegerCriterion
import LeanProofs.Results.PeakStencil.Window

namespace LeanProofs.Research.SevenReadingStability

structure TerminalCoefficients where
  start : Int
  peak : Int
  budget : Int

def terminalCoefficients (A : Int) : Nat → TerminalCoefficients
  | 0 => ⟨0, 1, 0⟩
  | 1 => ⟨1, 0, 0⟩
  | j+2 =>
    let p := terminalCoefficients A j
    let q := terminalCoefficients A (j+1)
    ⟨A*q.start + p.start, A*q.peak + p.peak, A*q.budget + p.budget + 1⟩

private theorem start_pos (A : Int) (hA : 1 ≤ A) (n : Nat) :
    0 < (terminalCoefficients A (n+1)).start := by
  have pair (j : Nat) : 0 ≤ (terminalCoefficients A j).start ∧
      0 < (terminalCoefficients A (j+1)).start := by
    induction j with
    | zero => exact ⟨by change 0 ≤ (0 : Int); decide, by change 0 < (1 : Int); decide⟩
    | succ j ih =>
      have h := Int.mul_pos (show 0 < A by omega) ih.2
      exact ⟨Int.le_of_lt ih.2, by
        change 0 < A * (terminalCoefficients A (j+1)).start +
          (terminalCoefficients A j).start
        omega⟩
  exact (pair n).2

theorem orbit_coefficients (A M D s : Int) (n : Nat) :
    orbit A M D s n = s * (terminalCoefficients A n).start +
      M * (terminalCoefficients A n).peak - D * (terminalCoefficients A n).budget := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [orbit, terminalCoefficients]
    | succ n =>
      cases n with
      | zero => simp [orbit, terminalCoefficients]
      | succ n =>
        rw [orbit.eq_3, ih n (by omega), ih (n+1) (by omega), terminalCoefficients.eq_3]
        dsimp only
        grind

def terminalCapacity (A M D : Int) (n : Nat) : Int :=
  let c := terminalCoefficients A n
  min M ((M - M*c.peak + D*c.budget) / c.start)

theorem le_terminalCapacity_iff (A M D s : Int) (hA : 1 ≤ A) (n : Nat) :
    s ≤ terminalCapacity A M D (n+1) ↔ s ≤ M ∧ orbit A M D s (n+1) ≤ M := by
  unfold terminalCapacity
  rw [Int.le_min, Int.le_ediv_iff_mul_le (start_pos A hA n), orbit_coefficients]
  omega

theorem half_le_capacity (A M D : Int) (hA : 1 ≤ A) (n : Nat) (f : Nat → Int)
    (hf : HalfOK (n+1) A M D f) : f 1 ≤ terminalCapacity A M D (n+1) := by
  have h := (hf.2.1 (n+1) (Nat.le_refl _)).2
  have hlo := orbit_le_half (n+1) A M D (f 1) (by omega) f hf (Int.le_refl _)
    (n+1) (Nat.le_refl _)
  exact (le_terminalCapacity_iff A M D (f 1) hA n).2
    ⟨(hf.2.1 1 (by omega)).2, Int.le_trans hlo h⟩

private theorem zero_orbit (A M D : Int) (hA : 0 ≤ A) (hM : 0 ≤ M) (hMD : M ≤ D)
    (j : Nat) : orbit A M D 0 j ≤ M ∧ orbit A M D 0 (j+1) ≤ 0 := by
  induction j with
  | zero => simp [orbit]
  | succ j ih =>
    have hm := Int.mul_nonpos_of_nonneg_of_nonpos hA ih.2
    exact ⟨by omega, by change A * orbit A M D 0 (j+1) + orbit A M D 0 j - D ≤ 0; omega⟩

theorem half_attains_capacity (A M D : Int) (hA : 3 ≤ A) (hM : 0 ≤ M) (hMD : M ≤ D)
    (n : Nat) : ∃ f : Nat → Int, HalfOK (n+1) A M D f ∧
      f 1 = terminalCapacity A M D (n+1) := by
  let s := terminalCapacity A M D (n+1)
  have test (t : Int) := le_terminalCapacity_iff A M D t (by omega) n
  have hs := (test s).1 (Int.le_refl s)
  have hz := (test 0).2 ⟨hM, (zero_orbit A M D (by omega) hM hMD (n+1)).1⟩
  exact ⟨_, clipped_orbit_half (n+1) A M D s (by omega) hM hMD
    (orbit_caps A M D s hA hs.1 n hs.2), Int.max_eq_right hz⟩

def JointFeasible (l r : Nat) (A M D : Int) : Prop :=
  ∃ u v : Nat → Int, HalfOK l A M D u ∧ HalfOK r A M D v ∧
    bounded D (A*M - (u 1 + v 1))

/-- Both endpoint distances are positive, and need not be equal. -/
theorem joint_feasible_iff (l r : Nat) (A M D : Int) (hA : 3 ≤ A) :
    JointFeasible (l+1) (r+1) A M D ↔ 0 ≤ M ∧ M ≤ D ∧
      A*M ≤ D + terminalCapacity A M D (l+1) + terminalCapacity A M D (r+1) := by
  constructor
  · rintro ⟨u, v, hu, hv, _, hc⟩
    have h₁ := hu.2.1 1 (by omega)
    have h₂ := (hv.2.1 1 (by omega)).2
    have hL := half_le_capacity A M D (by omega) l u hu
    have hR := half_le_capacity A M D (by omega) r v hv
    unfold bounded at h₁
    have hAM := Int.mul_le_mul_of_nonneg_right (show (3 : Int) ≤ A from hA)
      (show 0 ≤ M by omega)
    omega
  · rintro ⟨hM, hMD, h⟩
    obtain ⟨u, hu, hL⟩ := half_attains_capacity A M D hA hM hMD l
    obtain ⟨v, hv, hR⟩ := half_attains_capacity A M D hA hM hMD r
    have h₁ := (hu.2.1 1 (by omega)).2
    have h₂ := (hv.2.1 1 (by omega)).2
    have hAM := Int.mul_le_mul_of_nonneg_right hA hM
    exact ⟨u, v, hu, hv, by unfold bounded; omega⟩

/-- The unsigned left half is indexed outward, so its stencil has its off-diagonals swapped. -/
def PhysicalFeasible (l r : Nat) (A M D : Int) : Prop :=
  ∃ left right : Nat → Int,
    (left 0 = M ∧ (∀ j ≤ l, bounded M (left j)) ∧
      ∀ j, j+2 ≤ l → bounded D (A * left (j+1) + left (j+2) - left j)) ∧
    HalfOK r A M D right ∧ bounded D (A*M + left 1 - right 1)

private theorem physical_iff_signed (l r : Nat) (A M D : Int) :
    PhysicalFeasible l r A M D ↔ JointFeasible l r A M D := by
  let flip := LeanProofs.Results.PeakStencil.reflect
  have involution (f : Nat → Int) : flip (flip f) = f := by
    funext j
    by_cases h : j % 2 = 0 <;> simp [flip, LeanProofs.Results.PeakStencil.reflect, h]
  have reflect_spec (left right : Nat → Int) :
      ((left 0 = M ∧ (∀ j ≤ l, bounded M (left j)) ∧
        ∀ j, j+2 ≤ l → bounded D (A * left (j+1) + left (j+2) - left j)) ∧
        HalfOK r A M D right ∧ bounded D (A*M + left 1 - right 1)) ↔
      HalfOK l A M D (flip left) ∧ HalfOK r A M D right ∧
        bounded D (A*M - (flip left 1 + right 1)) := by
    have box (j : Nat) : bounded M (left j) ↔ bounded M (flip left j) := by
      dsimp [flip, LeanProofs.Results.PeakStencil.reflect, bounded]
      split <;> omega
    have output (j : Nat) :
        bounded D (A * left (j+1) + left (j+2) - left j) ↔
        bounded D (A * flip left (j+1) + flip left j - flip left (j+2)) := by
      by_cases h : j%2 = 0
      · have h₁ : (j+1)%2 ≠ 0 := by omega
        have h₂ : (j+2)%2 = 0 := by omega
        simp only [flip, LeanProofs.Results.PeakStencil.reflect, h, h₁, h₂,
          ite_true, ite_false, Int.mul_neg, bounded]
        omega
      · have h₁ : (j+1)%2 = 0 := by omega
        have h₂ : (j+2)%2 ≠ 0 := by omega
        simp only [flip, LeanProofs.Results.PeakStencil.reflect, h, h₁, h₂,
          ite_true, ite_false, bounded]
        omega
    have middle : bounded D (A*M + left 1 - right 1) ↔
        bounded D (A*M - (flip left 1 + right 1)) := by
      change bounded D (A*M + left 1 - right 1) ↔ bounded D (A*M - (-left 1 + right 1))
      unfold bounded
      omega
    exact and_congr (and_congr Iff.rfl (and_congr
      (forall_congr' fun j => forall_congr' fun _ => box j)
      (forall_congr' fun j => forall_congr' fun _ => output j))) (and_congr Iff.rfl middle)
  constructor
  · rintro ⟨left, right, h⟩
    exact ⟨flip left, right, (reflect_spec left right).1 h⟩
  · rintro ⟨u, v, h⟩
    refine ⟨flip u, v, (reflect_spec (flip u) v).2 ?_⟩
    rwa [involution]

/-- Exact integer feasibility for a peak normalized to `+M` in the physical stencil. -/
theorem physical_joint_feasible_iff (l r : Nat) (A M D : Int) (hA : 3 ≤ A) :
    PhysicalFeasible (l+1) (r+1) A M D ↔ 0 ≤ M ∧ M ≤ D ∧
      A*M ≤ D + terminalCapacity A M D (l+1) + terminalCapacity A M D (r+1) :=
  (physical_iff_signed ..).trans (joint_feasible_iff l r A M D hA)

theorem symmetric_capacity_iff_terminal (n : Nat) (A M D : Int) (hA : 3 ≤ A)
    (hM : 0 ≤ M) (hD : 0 ≤ D) :
    (M ≤ D ∧ A*M ≤ D + 2 * terminalCapacity A M D (n+1)) ↔ raw A M D (n+1) ≤ M := by
  have h := joint_feasible_iff n n A M D hA
  change Feasible (n+1) A M D ↔ _ at h
  rw [feasible_iff_terminal n A M D hA hM hD] at h
  constructor
  · intro hh
    exact h.2 ⟨hM, hh.1, by omega⟩
  · intro hh
    have hh' := h.1 hh
    exact ⟨hh'.2.1, by omega⟩

private theorem coefficients_three (n : Nat) :
    (terminalCoefficients 3 n).start = (LeanProofs.Results.PeakStencil.coeff n).start ∧
    (terminalCoefficients 3 n).peak = (LeanProofs.Results.PeakStencil.coeff n).peak ∧
    (terminalCoefficients 3 n).budget = (LeanProofs.Results.PeakStencil.coeff n).cap := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ n =>
      cases n with
      | zero => exact ⟨rfl, rfl, rfl⟩
      | succ j =>
        obtain ⟨a, b, c⟩ := ih j (by omega)
        obtain ⟨d, e, f⟩ := ih (j+1) (by omega)
        simp only [terminalCoefficients.eq_3, LeanProofs.Results.PeakStencil.coeff.eq_3,
          a, b, c, d, e, f, and_self]

theorem capacity_three (M D : Int) (n : Nat) :
    terminalCapacity 3 M D n = LeanProofs.Results.PeakStencil.capacity M D n := by
  obtain ⟨a, b, c⟩ := coefficients_three n
  simp [terminalCapacity, LeanProofs.Results.PeakStencil.capacity, a, b, c]

theorem physical_three (l r : Nat) (M D : Int) :
    PhysicalFeasible l r 3 M D ↔
      ∃ left right : Nat → Int, LeanProofs.Results.PeakStencil.PhysicalWindow M D l r left right :=
  Iff.rfl

theorem joint_asymmetric_example :
    PhysicalFeasible 2 3 4 6 17 ∧ ¬ PhysicalFeasible 2 3 4 6 16 ∧
      ¬ PhysicalFeasible 3 3 4 6 17 := by
  simp only [physical_joint_feasible_iff 1 2 4 6 17 (by decide),
    physical_joint_feasible_iff 1 2 4 6 16 (by decide),
    physical_joint_feasible_iff 2 2 4 6 17 (by decide)]
  decide

end LeanProofs.Research.SevenReadingStability
