import LeanProofs.Results.TripleMoveReachability.Proof

namespace LeanProofs.TripleMoves

/-- A nonzero transfer between neighbors preserves length and sum, but is not reachable. -/
theorem adjacent_transfer_counterexample (pre post : List Int) (a b t : Int) (ht : t ≠ 0) :
    let xs := pre ++ a :: b :: post
    let ys := pre ++ (a - t) :: (b + t) :: post
    xs.length = ys.length ∧ xs.sum = ys.sum ∧ ¬ Reachable xs ys := by
  have invariants :
      let xs := pre ++ a :: b :: post
      let ys := pre ++ (a - t) :: (b + t) :: post
      xs.length = ys.length ∧ xs.sum = ys.sum ∧ moment ys = moment xs + t := by
    induction pre with
    | nil =>
      simp only [List.nil_append, List.length_cons, List.sum_cons, moment, true_and]
      constructor <;> omega
    | cons c pre ih =>
      obtain ⟨hl, hs, hm⟩ := ih
      simp only [List.cons_append, List.length_cons, List.sum_cons, moment]
      exact ⟨congrArg Nat.succ hl, congrArg (c + ·) hs, by omega⟩
  obtain ⟨hl, hs, hm⟩ := invariants
  refine ⟨hl, hs, ?_⟩
  intro h
  have hmoment := ((reachable_iff _ _).mp h).2.2
  exact ht (by omega)

end LeanProofs.TripleMoves
