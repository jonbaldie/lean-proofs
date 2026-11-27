import LeanProofs.Research.TwoOmissions.Basic

namespace TwoOmissions

/-- A self-map of a finite state set which omits exactly one value has
one double fiber. Every other nonempty fiber consists of one point. -/
theorem defectOneFibers (f : Q n → Q n) (e : Q n) (miss : ∀ x, f x ≠ e)
    (onto : ∀ y, y ≠ e → ∃ x, f x = y) :
    ∃ p q t, p ≠ q ∧ (∀ x, f x = t ↔ x = p ∨ x = q) ∧
      ∀ y, y ≠ e → y ≠ t → ∃ x, f x = y ∧ ∀ z, f z = y → z = x := by
  classical
  let outputs := (List.finRange n).erase e
  let pick (y : Q n) := if h : y ≠ e then Classical.choose (onto y h) else e
  have spec (y : Q n) (hy : y ≠ e) : f (pick y) = y := by
    simpa [pick, hy] using Classical.choose_spec (onto y hy)
  have memOutput (y : Q n) : y ∈ outputs ↔ y ≠ e := by
    simp only [outputs, (List.nodup_finRange n).mem_erase_iff, List.mem_finRange,
      and_true]
  let reps := outputs.map pick
  have ndup : reps.Nodup := by
    apply List.pairwise_map.mpr
    apply (List.nodup_finRange n |>.erase e).imp_of_mem
    intro a b ha hb hab he
    exact hab (((spec a ((memOutput a).mp ha)).symm.trans (congrArg f he)).trans
      (spec b ((memOutput b).mp hb)))
  have size : reps.length = n-1 := by
    simp [reps, outputs, List.length_erase_of_mem (List.mem_finRange e)]
  have hn := e.isLt
  obtain ⟨q, hq⟩ : ∃ q, q ∉ reps := by
    apply Classical.byContradiction
    intro h
    have hle := (List.nodup_finRange n).length_le_of_subset (l₂ := reps)
      (fun x _ => Classical.byContradiction (fun hx => h ⟨x, hx⟩))
    simp only [List.length_finRange, size] at hle
    omega
  have cover (x : Q n) (hx : x ≠ q) : x ∈ reps := by
    apply Classical.byContradiction
    intro h
    have d : (x :: q :: reps).Nodup := by simp [List.nodup_cons, ndup, hq, hx, h]
    have hle := d.length_le_of_subset (l₂ := List.finRange n) (fun i _ => List.mem_finRange i)
    simp only [List.length_cons, List.length_finRange, size] at hle
    omega
  have canonical (x : Q n) (hx : x ≠ q) : x = pick (f x) := by
    obtain ⟨y, hy, hxy⟩ := List.mem_map.mp (cover x hx)
    rw [← hxy, spec y ((memOutput y).mp hy)]
  have hp : pick (f q) ≠ q := by
    intro he
    apply hq
    exact he ▸ List.mem_map_of_mem ((memOutput (f q)).mpr (miss q))
  refine ⟨pick (f q), q, f q, hp, ?_, ?_⟩
  · intro x
    constructor
    · intro he
      by_cases h : x = q
      · exact Or.inr h
      · exact Or.inl ((canonical x h).trans (congrArg pick he))
    · rintro (rfl | rfl)
      · exact spec (f q) (miss q)
      · rfl
  · intro y hy ht
    refine ⟨pick y, spec y hy, ?_⟩
    intro z hz
    have h : z ≠ q := fun h => ht (hz.symm.trans (congrArg f h))
    exact (canonical z h).trans (congrArg pick hz)

end TwoOmissions
