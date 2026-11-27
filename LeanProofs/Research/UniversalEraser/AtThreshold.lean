import LeanProofs.Research.UniversalEraser.Separation
import LeanProofs.Research.UniversalEraser.Rigidity

namespace LeanProofs.Research.UniversalEraser

open LeanProofs.Results.EraserFork LeanProofs.Research.ProtectedEraser

theorem threshold_first_block {s : Word} {n : Nat} (ha : AdjFrom none s) (hc : TopCovers s n)
    (hn : 3 ≤ n) (small : s.length ≤ 5*n + (if n = 3 then 3 else 4)) :
    ∃ x y t, s.take 6 = [x,y,x,y,x,t] ∧ x ≠ y ∧ x ≠ t ∧ y ≠ t := by
  apply first_tight_block ha
  intro x
  by_cases eq : n = 3
  · subst n
    obtain ⟨p, hp, len⟩ := open_endpoint_before (t := [x]) (k := 1) ha hc (by simp) (by decide) rfl
    exact ⟨p, by simp at small; omega, hp⟩
  · have t := early_tight (f := 1) ha hc (by simpa [eq] using small) (by decide) (by omega)
    obtain ⟨i, hi, bound⟩ := hard_next_le (k := 0) hc (by omega) x
    change i ≤ hardPos s 1 at bound
    exact ⟨i, by omega, hi⟩

theorem threshold_windows {s : Word} {n : Nat} (ha : AdjFrom none s) (hc : TopCovers s n)
    (hn : 5 ≤ n) (len : s.length ≤ 5*n+4) :
    ∀ i, i+3 ≤ n → TightWindow s (5*i) := by
  intro i room
  cases i with
  | zero =>
    obtain ⟨x,y,t,front,xy,xt,yt⟩ := threshold_first_block ha hc (by omega)
      (by simpa [show n ≠ 3 by omega] using len)
    refine ⟨x,y,x,t,?_,?_,?_,?_,?_,?_,xy,xt,yt,Or.inl rfl⟩
    all_goals
      rw [← List.getElem?_take_of_lt (j := 6) (by decide), front]
      rfl
  | succ i =>
    have hp := hard_positions_at_threshold (f := i+1) ha hc len hn (by omega) (by omega)
    have next := hard_positions_at_threshold (f := i+1+1) ha hc len hn (by omega) (by omega)
    rw [← hp]
    apply tight_window_of_extensions ha (hard_end hc (by omega) (by omega)) (fun _ => hard_least)
    intro x
    obtain ⟨j,hj,le⟩ := hard_next_le (k := i+1) hc (by omega) x
    exact ⟨j,hj,by omega⟩

theorem threshold_tight_cut {s : Word} {n : Nat} (ha : AdjFrom none s) (hc : TopCovers s n)
    (hn : 5 ≤ n) (len : s.length = 5*n+4) : TightCut s n :=
  ⟨len, threshold_windows ha hc hn (by omega),
   threshold_windows (protected_reverse ha) (topCovers_reverse hc) hn (by simp [len])⟩

theorem threshold_triples {s : Word} {n : Nat} (ha : AdjFrom none s) (hc : TopCovers s n)
    (hn : 5 ≤ n) (len : s.length ≤ 5*n+4) (t : Word) (ht : t.length = 3) :
    ∃ i ≤ 17, Ends s t i := by
  obtain ⟨i, he, bound⟩ := open_endpoint_before (k := n-4) ha hc
    (t := t) (fun h => by simp [h] at ht) (by omega) (by omega)
  exact ⟨i, by omega, he⟩

end LeanProofs.Research.UniversalEraser
