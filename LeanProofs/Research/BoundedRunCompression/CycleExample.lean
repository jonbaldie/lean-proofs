import LeanProofs.Research.BoundedRunCompression.ModularCycle

namespace LeanProofs.Research.BoundedRunCompression

private def exclusions : List Exclusion := [⟨2, 0, by decide⟩, ⟨3, 1, by decide⟩]

private theorem dividesSix : ∀ g ∈ exclusions, g.modulus ∣ 6 := by
  intro g hg
  simp only [exclusions, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> decide

theorem worked_example_costs :
    ([0, 1, 2, 3, 4, 5] : List Int).map (cycleCost (compiledCycle exclusions 6)) =
      [18, 18, 18, 17, 19, 17] := by decide

theorem worked_example_baseline_shifts (t : Int) :
    cycleCost (compiledCycle exclusions 6) t ≤ 17 ↔ t = 3 ∨ t = 5 := by
  change cycleCost (compiledCycle exclusions 6) t ≤ compiledBase exclusions 6 ↔ _
  rw [compiled_baseline_shifts exclusions 6 (by decide) dividesSix t]
  constructor
  · rintro ⟨h₀, h₆, h⟩
    have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim ((by decide : violations exclusions 0 ≠ 0) h)
    · exact False.elim ((by decide : violations exclusions 1 ≠ 0) h)
    · exact False.elim ((by decide : violations exclusions 2 ≠ 0) h)
    · exact Or.inl rfl
    · exact False.elim ((by decide : violations exclusions 4 ≠ 0) h)
    · exact Or.inr rfl
  · rintro (rfl | rfl) <;> decide

end LeanProofs.Research.BoundedRunCompression
