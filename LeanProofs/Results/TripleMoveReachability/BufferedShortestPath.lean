import LeanProofs.Results.TripleMoveReachability.BufferedSchedule
import LeanProofs.Results.TripleMoveReachability.ListUnitPath

namespace LeanProofs.TripleMoves

/-- For nonnegative rows in the same length, sum, and first-moment fiber, adding one
per entry gives a nonnegative unit-move path of length equal to the sum of the
absolute stencil coefficients. No shorter unit path exists even on signed rows. -/
theorem one_buffer_shortest_path {xs ys : List Int}
    (hx : RowFloor 0 xs) (hy : RowFloor 0 ys)
    (hl : xs.length = ys.length) (hs : xs.sum = ys.sum) (hm : moment xs = moment ys) :
    ∃ c : Nat → Int,
      Padded xs.length c ∧ ys = displace xs c ∧
      (∀ d : Nat → Int, Padded xs.length d → ys = displace xs d → d = c) ∧
      ListUnitPath (RowFloor 0) (mass c xs.length) (withBuffer 1 xs) (withBuffer 1 ys) ∧
      ∀ k, ListUnitPath (fun _ => True) k (withBuffer 1 xs) (withBuffer 1 ys) → mass c xs.length ≤ k := by
  obtain ⟨c, ⟨hc, hys⟩, hunique⟩ := exists_unique_padded_of_invariants hl hs hm
  have hbase (j : Nat) (hj : j < xs.length) : (xs[j]?).getD 0 = xs[j] := by
    simp [List.getElem?_eq_getElem hj]
  have hx' (j : Nat) (hj : j < xs.length) : 0 ≤ (xs[j]?).getD 0 := by
    rw [hbase j hj]
    exact (rowFloor_iff_getElem 0 xs).mp hx j hj
  have hy' (j : Nat) (hj : j < xs.length) : 0 ≤ (xs[j]?).getD 0 + curvature c j := by
    rw [hbase j hj]
    exact (rowFloor_displace_iff 0 xs c).mp (hys ▸ hy) j hj
  have path := one_buffer_schedule hc hx' hy'
  refine ⟨c, hc, hys, hunique, ?_, ?_⟩
  · apply path.toListUnitPath_withBuffer 0 1 xs ys hys
    intro q hq j hj
    have hh := hq j hj
    rw [hbase j hj] at hh
    omega
  · intro k h
    have hc' : Padded (withBuffer 1 xs).length c := by simpa using hc
    have hys' : withBuffer 1 ys = displace (withBuffer 1 xs) c := by
      rw [displace_withBuffer, ← hys]
    simpa using h.lowerBound hc' hys'

private theorem zero_buffer_first_step {ys : List Int} (h : ListUnitMove [1, 0, 0, 1] ys) :
    ¬ RowFloor 0 ys := by
  obtain ⟨site, s, hlo, hhi, unit, hys⟩ := h.exists_impulse
  have hsite : site = 2 ∨ site = 3 := by simp at hhi; omega
  subst ys
  rcases hsite with rfl | rfl <;> rcases unit with rfl | rfl <;> unfold RowFloor <;> decide

/-- These two nonnegative rows have equal invariants, but no nonnegative unit path
joins them without a buffer. In fact every first move leaves the nonnegative orthant. -/
theorem zero_buffer_counterexample :
    RowFloor 0 [1, 0, 0, 1] ∧ RowFloor 0 [0, 1, 1, 0] ∧
    ([1, 0, 0, 1] : List Int).length = [0, 1, 1, 0].length ∧
    ([1, 0, 0, 1] : List Int).sum = [0, 1, 1, 0].sum ∧
    moment [1, 0, 0, 1] = moment [0, 1, 1, 0] ∧
    ∀ k, ¬ ListUnitPath (RowFloor 0) k [1, 0, 0, 1] [0, 1, 1, 0] := by
  refine ⟨by unfold RowFloor; decide, by unfold RowFloor; decide, by decide, by decide, by decide, ?_⟩
  intro k h
  have first {xs ys : List Int} {k : Nat} (h : ListUnitPath (RowFloor 0) k xs ys) :
      xs = ys ∨ ∃ zs, ListUnitMove xs zs ∧ RowFloor 0 zs := by
    cases h with
    | refl => exact .inl rfl
    | step _ move tail =>
      refine .inr ⟨_, move, ?_⟩
      cases tail with
      | refl hs => exact hs
      | step hs _ _ => exact hs
  rcases first h with he | ⟨_, move, ok⟩
  · exact (by decide : ([1, 0, 0, 1] : List Int) ≠ [0, 1, 1, 0]) he
  · exact zero_buffer_first_step move ok

end LeanProofs.TripleMoves
