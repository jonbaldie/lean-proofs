import Std

namespace LeanProofs.TripleMoves.GraphTie

/-- Priority among simultaneous crossings. Scripts at a crossing are nonzero. -/
def Before (c : α → Int) (rank : α → Nat) (a b : α) : Prop :=
  (c a < 0 ∧ 0 < c b) ∨ ((c a < 0 ↔ c b < 0) ∧ c b < c a) ∨
    (c a = c b ∧ ((0 < c a ∧ rank a < rank b) ∨ (c a < 0 ∧ rank b < rank a)))

/-- At a half-integer, positive error means a positive jump is already taken,
    or a negative jump is still pending. -/
def High (c : α → Int) (done_ : α → Prop) (v : α) : Prop :=
  (0 < c v ∧ done_ v) ∨ (c v < 0 ∧ ¬ done_ v)

private theorem nonneg_sum {l : List Int} (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs := ih (fun a ha => h a (by simp [ha]))
    simp only [List.sum_cons]; omega

private theorem zero_of_zero_sum {l : List Int} (h : ∀ x ∈ l, 0 ≤ x) (hz : l.sum = 0) :
    ∀ x ∈ l, x = 0 := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have ha := h a (by simp)
    have ht : ∀ z ∈ as, 0 ≤ z := fun z hm => h z (by simp [hm])
    have hs := nonneg_sum ht
    simp only [List.sum_cons] at hz
    intro z hm
    rcases List.mem_cons.mp hm with rfl | hm
    · omega
    · exact ih ht (by omega) z hm

private theorem opposite_sum (c : α → Int) (v : α) (ns : List α) :
    (ns.map (fun w => c v - c w)).sum = -(ns.map (fun w => c w - c v)).sum := by
  induction ns with
  | nil => simp
  | cons w ws ih => simp only [List.map_cons, List.sum_cons]; omega

/-- At a harmonic star of arbitrary degree with a simultaneous local tie, an
    extreme sign pattern cannot occur on the critical side of a valid order. -/
theorem shared_half_error (ns : List α) (v : α) (c : α → Int) (rank : α → Nat)
    (done_ : α → Prop) (prefix_ : ∀ a b, Before c rank a b → done_ b → done_ a)
    (_center : c v ≠ 0) (tied : ∀ w ∈ ns, c w ≠ 0)
    (harmonic : (ns.map (fun w => c w - c v)).sum = 0)
    (side : (High c done_ v → ∃ w ∈ ns, rank w < rank v) ∧
            (¬ High c done_ v → ∃ w ∈ ns, rank v < rank w)) :
    ∃ w ∈ ns, (High c done_ w ↔ High c done_ v) := by
  classical
  by_cases flat : ∀ w ∈ ns, c w = c v
  · by_cases hv : High c done_ v
    · obtain ⟨w, hw, hr⟩ := side.1 hv
      refine ⟨w, hw, ?_⟩
      have eq := flat w hw
      have h₁ := prefix_ w v; have h₂ := prefix_ v w
      unfold Before at h₁ h₂; unfold High at hv ⊢
      by_cases da : done_ w <;> by_cases dv : done_ v <;> simp_all <;> omega
    · obtain ⟨w, hw, hr⟩ := side.2 hv
      refine ⟨w, hw, ?_⟩
      have eq := flat w hw
      have h₁ := prefix_ w v; have h₂ := prefix_ v w
      unfold Before at h₁ h₂; unfold High at hv ⊢
      by_cases da : done_ w <;> by_cases dv : done_ v <;> simp_all <;> omega
  · have both (f : α → Int) (hz : (ns.map f).sum = 0)
        (hne : ¬ ∀ w ∈ ns, f w = 0) : ∃ w ∈ ns, f w < 0 := by
      apply Classical.byContradiction
      intro hh
      apply hne
      have nn : ∀ x ∈ ns.map f, 0 ≤ x := by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
        have h : ¬ f w < 0 := fun hl => hh ⟨w, hw, hl⟩
        omega
      exact fun w hw => zero_of_zero_sum nn hz _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
    obtain ⟨a, ha, hlt⟩ := both _ harmonic (fun h => flat (fun w hw => by have := h w hw; omega))
    have hz := opposite_sum c v ns
    rw [harmonic] at hz
    obtain ⟨b, hb, hgt⟩ := both (fun w => c v - c w) (by simpa using hz)
      (fun h => flat (fun w hw => by have := h w hw; omega))
    have h₁ := prefix_ a v; have h₂ := prefix_ v a
    have h₃ := prefix_ b v; have h₄ := prefix_ v b
    have h₅ := prefix_ a b
    have na := tied a ha; have nb := tied b hb
    have either : (High c done_ a ↔ High c done_ v) ∨ (High c done_ b ↔ High c done_ v) := by
      unfold Before at h₁ h₂ h₃ h₄ h₅; unfold High
      by_cases da : done_ a <;> by_cases db : done_ b <;> by_cases dv : done_ v <;>
        simp [da, db, dv] at h₁ h₂ h₃ h₄ h₅ ⊢ <;> omega
    rcases either with h | h
    · exact ⟨a, ha, h⟩
    · exact ⟨b, hb, h⟩

end LeanProofs.TripleMoves.GraphTie
