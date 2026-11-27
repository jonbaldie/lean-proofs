import LeanProofs.Research.UniversalEraser.Gap
import LeanProofs.Research.UniversalEraser.Finite

namespace LeanProofs.Research.UniversalEraser.Odd

open LeanProofs.Results.EraserFork

private def eraseSearch : Nat → Word → Bool
  | 0, w => w.isEmpty
  | fuel+1, w => w.isEmpty || (oneStep w).any (eraseSearch fuel)

private theorem eraseSearch_sound {n : Nat} {w : Word} (h : eraseSearch n w) : Steps w [] := by
  induction n generalizing w with
  | zero =>
    simp [eraseSearch] at h
    subst w
    exact .refl []
  | succ n ih =>
    simp only [eraseSearch, Bool.or_eq_true, List.isEmpty_iff, List.any_eq_true] at h
    rcases h with rfl | ⟨u, hu, he⟩
    · exact .refl []
    · exact .tail (mem_oneStep.mp hu) (ih he)

private def erased (w : Word) := decide (w.length ≤ 12) && eraseSearch (w.length/2) w

/-- The start cuts preceding a survivor. Each retained letter has an erased left gap. -/
private def nextCuts (s : Word) (k : Nat) (x : Letter) : List Nat :=
  ((List.range (min (s.length-k) 13)).filter fun d =>
    s[k+d]? == some x && erased ((s.drop k).take d)).map (fun d => k+d+1)

private def run (s : Word) : Word → List Nat → List Nat
  | [], cuts => cuts
  | x :: t, cuts => run s t (cuts.flatMap (fun k => nextCuts s k x)).eraseDups

def keep (s t : Word) : Bool :=
  (run s t [0]).any fun k => erased (s.drop k)

private theorem nextCuts_sound {s : Word} {k j : Nat} {x : Letter}
    (h : j ∈ nextCuts s k x) : ∃ g, s.drop k = g ++ x :: s.drop j ∧ Steps g [] := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
  have result : s[k+d]? = some x ∧ erased ((s.drop k).take d) = true := by
    simpa only [Bool.and_eq_true, beq_iff_eq] using (List.mem_filter.mp hd).2
  obtain ⟨ix, yes⟩ := result
  refine ⟨_, ?_, eraseSearch_sound (Bool.and_eq_true_iff.mp yes).2⟩
  have drop := List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp ix).1
  rw [(List.getElem?_eq_some_iff.mp ix).2] at drop
  rw [← drop, ← List.drop_drop]
  exact (List.take_append_drop ..).symm

private theorem run_sound {s t : Word} {cuts : List Nat} {j : Nat} (h : j ∈ run s t cuts) :
    ∃ k ∈ cuts, ∃ pre, s.drop k = pre ++ s.drop j ∧ Steps pre t := by
  induction t generalizing cuts with
  | nil => exact ⟨j, h, [], rfl, .refl _⟩
  | cons x t ih =>
    obtain ⟨i, hi, pre, e, hs⟩ := ih h
    obtain ⟨k, hk, hit⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hi)
    obtain ⟨g, eg, erase⟩ := nextCuts_sound hit
    exact ⟨k, hk, g ++ x :: pre, by simp [eg, e], (GapRun.cons erase (steps_iff_gapRun.mp hs)).steps⟩

theorem keep_sound {s t : Word} (yes : keep s t) : Steps s t := by
  obtain ⟨j, hj, he⟩ := List.any_eq_true.mp yes
  obtain ⟨k, hk, pre, e, hs⟩ := run_sound hj
  obtain rfl := List.mem_singleton.mp hk
  have shape : s = pre ++ s.drop j := by simpa using e
  have tail := eraseSearch_sound (Bool.and_eq_true_iff.mp he).2
  obtain step : Steps (pre ++ s.drop j) pre := by simpa using Steps.context pre [] tail
  rw [← shape] at step
  exact step.trans hs

def targets : Nat → List Word
  | 0 => [[]]
  | n+1 => ([.a,.b,.c] : Word).flatMap (fun x => (targets n).map (x :: ·))

theorem target_mem (w : Word) : w ∈ targets w.length := by
  induction w with
  | nil => simp [targets]
  | cons x w ih =>
    exact List.mem_flatMap.mpr ⟨x, by cases x <;> decide, List.mem_map.mpr ⟨_, ih, rfl⟩⟩

end LeanProofs.Research.UniversalEraser.Odd
