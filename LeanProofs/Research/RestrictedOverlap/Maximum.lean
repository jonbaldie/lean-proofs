import LeanProofs.Research.RestrictedOverlap.Basic

namespace RestrictedOverlap

private theorem maximum_bounded (P : Nat → Prop) (zero : P 0) (cap : Nat) :
    ∃ k, P k ∧ k ≤ cap ∧ ∀ j, P j → j ≤ cap → j ≤ k := by
  induction cap with
  | zero => exact ⟨0,zero,Nat.le_refl _,fun _ _ hj => hj⟩
  | succ cap ih =>
    by_cases h : P (cap+1)
    · exact ⟨_,h,Nat.le_refl _,fun _ _ hj => hj⟩
    · obtain ⟨k,hk,le,all⟩ := ih
      exact ⟨k,hk,by omega,fun j hj bound => all j hj (by
        have : j ≠ cap+1 := fun eq => h (eq ▸ hj)
        omega)⟩

/-- The largest number of length-n words among codes satisfying a property. -/
noncomputable def maximumSize (q n : Nat) (property : (Word q → Bool) → Prop) : Nat :=
  Classical.choose (maximum_bounded
    (fun k => k = 0 ∨ ∃ C, property C ∧ size q n C = k) (Or.inl rfl) (q^n))

theorem le_maximumSize {F : (Word q → Bool) → Prop} (h : F C) :
    size q n C ≤ maximumSize q n F := by
  apply (Classical.choose_spec (maximum_bounded _ (Or.inl rfl) _)).2.2 _ (Or.inr ⟨C,h,rfl⟩)
  simpa [size] using List.length_filter_le C (words q n)

theorem maximumSize_attained {F : (Word q → Bool) → Prop} (hf : F (fun _ => false)) :
    ∃ C, F C ∧ size q n C = maximumSize q n F := by
  have h := (Classical.choose_spec (maximum_bounded
    (fun k => k = 0 ∨ ∃ C, F C ∧ size q n C = k) (Or.inl rfl) (q^n))).1
  change maximumSize q n F = 0 ∨ _ at h
  rcases h with h | h
  · exact ⟨_,hf,by simp [size,h]⟩
  · exact h

noncomputable abbrev codeMaximum (D : List Nat) (q n : Nat) := maximumSize q n (Safe D n)

end RestrictedOverlap
