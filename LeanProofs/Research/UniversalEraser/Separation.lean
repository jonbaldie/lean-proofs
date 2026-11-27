import LeanProofs.Research.UniversalEraser.Hard
import LeanProofs.Research.UniversalEraser.Windows

namespace LeanProofs.Research.UniversalEraser

open LeanProofs.Results.EraserFork LeanProofs.Research.ProtectedEraser

private theorem hard_middle {s : Word} {n f k : Nat} (hc : TopCovers s n)
    (split : f + k + 1 = n) : MiddleFits s (hardWord s f) (hardWord s.reverse k) := by
  intro x
  apply middle_endpoint
  apply hc
  simp [hardWord_length]
  omega

private theorem hard_separation {s : Word} {n f k : Nat} (ha : AdjFrom none s)
    (hc : TopCovers s n) (hf : 0 < f) (hk : 0 < k) (split : f + k + 1 = n) :
    hardPos s f + hardPos s.reverse k + 8 ≤ s.length := by
  exact window_separation ha (protected_reverse ha) (hard_end hc hf (by omega))
    (fun _ => hard_least) (hard_end (topCovers_reverse hc) hk (by omega)) (fun _ => hard_least)
    (hard_middle hc split)

/-- Every nonempty prefix, including one chosen independently of the hard chain,
must leave room for the hard suffix and the middle letter. -/
theorem open_endpoint_before {s t : Word} {n k : Nat} (ha : AdjFrom none s)
    (hc : TopCovers s n) (ht : t ≠ []) (hk : 0 < k) (split : t.length + k + 1 = n) :
    ∃ p, Ends s t p ∧ p + 5*k + 8 ≤ s.length := by
  obtain ⟨i, hi⟩ := endpoint_available hc ht (by omega)
  obtain ⟨p, hp, least⟩ := least_endpoint hi
  have rc := topCovers_reverse hc
  have ra := protected_reverse ha
  have fit : MiddleFits s t (hardWord s.reverse k) := by
    intro x
    apply middle_endpoint
    apply hc
    simp [hardWord_length]
    omega
  have sep := window_separation ha ra hp least (hard_end rc hk (by omega)) (fun _ => hard_least) fit
  have r := hard_bound ra rc hk (by omega)
  exact ⟨p, hp, by omega⟩

private theorem hard_separation_eq {s : Word} {n f k : Nat} (ha : AdjFrom none s)
    (hc : TopCovers s n) (hf : 0 < f) (hk : 0 < k) (split : f + k + 1 = n)
    (eq : s.length = hardPos s f + hardPos s.reverse k + 8) :
    hardPos s f + 6 ≤ hardPos s (f+1) := by
  obtain ⟨x, late⟩ := window_seven_loose ha (protected_reverse ha) (hard_end hc hf (by omega))
    (fun _ => hard_least) (hard_end (topCovers_reverse hc) hk (by omega)) (fun _ => hard_least)
    (hard_middle hc split) eq
  obtain ⟨i, here, le⟩ := hard_next_le hc (show f < n by omega) x
  exact Nat.le_trans (late i here) le

/-- At any split with a nonempty target on each side, seven positions must separate
the two endpoints (their zero-based indices on opposite reads sum to at most L-8). -/
theorem two_sided_lower_bound {s : Word} {n : Nat} (ha : AdjFrom none s)
    (hc : TopCovers s n) (hn : 3 ≤ n) : 5*n+3 ≤ s.length := by
  have h := hard_separation (f := 1) (k := n-2) ha hc (by omega) (by omega) (by omega)
  have l := hard_bound ha hc (k := 1) (by omega) (by omega)
  have r := hard_bound (protected_reverse ha) (topCovers_reverse hc) (k := n-2) (by omega) (by omega)
  omega

/-- Equality in the separation bound forces the next hard letter to cost a sixth
position. If a neighboring split exists, that extra position raises the bound. -/
theorem sharp_odd_lower_bound {s : Word} {n : Nat} (ha : AdjFrom none s)
    (hc : TopCovers s n) (hn : 4 ≤ n) : 5*n+4 ≤ s.length := by
  apply Nat.le_of_not_gt
  intro small
  have l := hard_bound ha hc (k := 1) (by omega) (by omega)
  have rb := @hard_bound s.reverse n
  have r := rb (k := n-2) (protected_reverse ha) (topCovers_reverse hc) (by omega) (by omega)
  have sep := hard_separation (f := 1) (k := n-2) ha hc (by omega) (by omega) (by omega)
  have advance := hard_separation_eq (f := 1) (k := n-2) ha hc (by omega) (by omega) (by omega) (by omega)
  change hardPos s 1 + 6 ≤ hardPos s 2 at advance
  have next := hard_separation (f := 2) (k := n-3) ha hc (by omega) (by omega) (by omega)
  have r' := rb (k := n-3) (protected_reverse ha) (topCovers_reverse hc) (by omega) (by omega)
  omega

theorem early_tight {s : Word} {n f : Nat} (ha : AdjFrom none s)
    (hc : TopCovers s n) (len : s.length ≤ 5*n+4) (hf : 0 < f) (room : f+3 ≤ n) :
    hardPos s f = 5*f := by
  let k := n-1-f
  have split : f+k+1 = n := by dsimp [k]; omega
  have hk : 2 ≤ k := by omega
  have left := hard_bound ha hc (k := f) hf (by omega)
  have right := hard_bound (protected_reverse ha) (topCovers_reverse hc) (k := k) (by omega) (by omega)
  have sep := hard_separation ha hc hf (show 0 < k by omega) split
  apply Classical.byContradiction
  intro h
  have advance := hard_separation_eq ha hc hf (show 0 < k by omega) split (by omega)
  have next := hard_separation (f := f+1) (k := k-1) ha hc (by omega) (by omega) (by omega)
  have r' := hard_bound (protected_reverse ha) (topCovers_reverse hc) (k := k-1) (by omega) (by omega)
  omega

/-- At the odd candidate length every hard prefix through order n-2 is tight.
Applying the theorem to the reverse gives the same conclusion at the other end. -/
theorem hard_positions_at_threshold {s : Word} {n f : Nat} (ha : AdjFrom none s)
    (hc : TopCovers s n) (len : s.length ≤ 5*n+4) (hn : 5 ≤ n)
    (hf : 0 < f) (room : f+2 ≤ n) : hardPos s f = 5*f := by
  by_cases h : f+3 ≤ n
  · exact early_tight ha hc len hf h
  have split : 1+f+1 = n := by omega
  have hc' := topCovers_reverse hc
  have ha' := protected_reverse ha
  have len' : s.reverse.length ≤ 5*n+4 := by simpa using len
  have l := hard_bound ha hc (k := f) hf (by omega)
  have r := hard_bound ha' hc' (k := 1) (by omega) (by omega)
  have sep := hard_separation ha' hc' (by decide : 0 < 1) hf split
  simp only [List.reverse_reverse, List.length_reverse] at sep
  apply Classical.byContradiction
  intro h'
  have eq : s.reverse.length = hardPos s.reverse 1 + hardPos s.reverse.reverse f + 8 := by
    simp only [List.reverse_reverse, List.length_reverse]; omega
  have advance := hard_separation_eq ha' hc' (by decide : 0 < 1) hf split eq
  change hardPos s.reverse 1 + 6 ≤ hardPos s.reverse 2 at advance
  have two := early_tight (f := 2) ha' hc' len' (by omega) (by omega)
  omega

end LeanProofs.Research.UniversalEraser
