import LeanProofs.Research.ProtectedEraser.Proof

namespace LeanProofs.Research.UniversalEraser

open LeanProofs.Results.EraserFork

/-- Each retained letter follows an erasable gap. The final suffix also erases. -/
inductive GapRun : Word → Word → Prop
  | nil {gap : Word} : Steps gap [] → GapRun gap []
  | cons {gap rest target : Word} {x : Letter} :
      Steps gap [] → GapRun rest target → GapRun (gap ++ x :: rest) (x :: target)

theorem GapRun.steps {source target : Word} (run : GapRun source target) : Steps source target := by
  induction run with
  | nil erase => exact erase
  | @cons gap rest target x erase _ ih =>
    exact (Steps.context [] (x :: rest) erase).trans (by simpa using Steps.context [x] [] ih)

private theorem GapRun.refl (w : Word) : GapRun w w := by
  induction w with
  | nil => exact .nil (.refl [])
  | cons x rest ih => exact .cons (gap := []) (.refl []) ih

/-- Reinserting an erasable word at the cut enlarges the gap containing that cut. -/
theorem GapRun.insert {source target block : Word} (run : GapRun source target)
    (erase : Steps block []) (p q : Word) (cut : p ++ q = source) :
    GapRun (p ++ block ++ q) target := by
  induction run generalizing p q with
  | nil hg =>
    exact .nil ((Steps.context p q erase).trans (by simpa [cut] using hg))
  | @cons gap rest target x hg tail ih =>
    rcases List.append_eq_append_iff.mp cut with ⟨r, rfl, rfl⟩ | ⟨r, rfl, hr⟩
    · have enlarged := (Steps.context p r erase).trans (by simpa using hg)
      simpa only [List.append_assoc] using GapRun.cons enlarged tail
    · cases r with
      | nil =>
        simp only [List.append_nil, List.nil_append] at hr ⊢
        subst q
        have enlarged := (Steps.context gap [] erase).trans (by simpa using hg)
        simpa using GapRun.cons enlarged tail
      | cons y bs =>
        obtain ⟨rfl, hrest⟩ := List.cons.inj hr
        simpa only [List.append_assoc, List.cons_append] using
          GapRun.cons hg (ih bs q hrest.symm)

theorem steps_iff_gapRun {source target : Word} : Steps source target ↔ GapRun source target := by
  refine ⟨fun steps => ?_, GapRun.steps⟩
  induction steps with
  | refl => exact GapRun.refl _
  | tail step _ ih =>
    cases step with
    | pair p q x => exact ih.insert (.tail (Step.pair [] [] x) (.refl [])) p q rfl
    | sandwich p q x y h => exact ih.insert (.tail (Step.sandwich [] [] x y h) (.refl [])) p q rfl

open LeanProofs.Research.ProtectedEraser

private theorem adj_prefix {prev : Option Letter} (g q : Word)
    (adj : AdjFrom prev (g ++ q)) : AdjFrom prev g := by
  induction g generalizing prev with
  | nil => trivial
  | cons letter g ih => exact ⟨adj.1, ih adj.2⟩

private theorem internal_gap_length {x : Letter} {g rest : Word}
    (adj : AdjFrom (some x) (g ++ x :: rest)) (erase : Steps g []) :
    3 ≤ g.length := by
  cases erase with
  | refl => simp [AdjFrom] at adj
  | tail step _ =>
    have protectedGap : AdjFrom none g := by
      have h := adj_prefix g (x :: rest) adj
      cases g with
      | nil => trivial
      | cons letter g => exact ⟨Or.inl rfl, h.2⟩
    have := protected_step_length protectedGap step
    omega

private theorem length_after_retained (x : Letter) (n : Nat) {source : Word}
    (adj : AdjFrom (some x) source) (run : GapRun source (List.replicate n x)) :
    4 * n ≤ source.length := by
  induction n generalizing source with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ] at run
    cases run with
    | @cons g rest _ _ erase tail =>
      obtain ⟨_, h⟩ := adj_suffix g (x :: rest) (some x) adj
      have tailBound := ih h.2 tail
      have gapBound := internal_gap_length adj erase
      simp only [List.length_append, List.length_cons]
      omega

theorem protected_replicate_lower_bound (x : Letter) (n : Nat) {source : Word}
    (adj : AdjFrom none source) (keep : Steps source (List.replicate n x)) :
    4 * n - 3 ≤ source.length := by
  cases n with
  | zero => simp
  | succ n =>
    rw [List.replicate_succ] at keep
    cases steps_iff_gapRun.mp keep with
    | @cons g rest _ _ _ tail =>
      obtain ⟨_, h⟩ := adj_suffix g (x :: rest) none adj
      have := length_after_retained x n h.2 tail
      simp only [List.length_append, List.length_cons]
      omega

end LeanProofs.Research.UniversalEraser
