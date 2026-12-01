import LeanProofs.Research.ProtectedEraser.Binary

namespace LeanProofs.Research.ProtectedEraser

open LeanProofs.Results.EraserFork
open LeanProofs.Research.UniversalEraser (GapRun steps_iff_gapRun steps_reverse)

private def stretch (x y : Letter) : Word := [x,y,x,y,x]

private def Inflatable (s : Word) : Prop :=
  ∀ (p : Word) (x : Letter) (q : Word), s = p ++ x :: q →
    ∃ y, y ≠ x ∧ Steps (p ++ stretch x y ++ q) []

private theorem mark_append {u v p q : Word} {x : Letter} (h : u ++ v = p ++ x :: q) :
    (∃ r, u = p ++ x :: r ∧ q = r ++ v) ∨ (∃ l, p = u ++ l ∧ v = l ++ x :: q) := by
  induction u generalizing p with
  | nil => exact .inr ⟨p,rfl,h⟩
  | cons y ys ih =>
    cases p with
    | nil =>
      have e : y = x ∧ ys ++ v = q := List.cons.inj h
      exact .inl ⟨ys, by simp [e.1], e.2.symm⟩
    | cons z zs =>
      have e : y = z ∧ ys ++ v = zs ++ x :: q := List.cons.inj h
      rcases ih e.2 with ⟨r, er, hr⟩ | ⟨l, el, hl⟩
      · exact .inl ⟨r, by simp [e.1, er], hr⟩
      · exact .inr ⟨l, by simp [e.1, el], hl⟩

private theorem inflatable_context {p block q : Word} (eb : Steps block [])
    (ib : Inflatable block) (iq : Inflatable (p ++ q)) (eq : Steps (p ++ q) []) :
    Inflatable (p ++ block ++ q) := by
  intro l x r hm
  rcases mark_append hm with ⟨tail, hl, rfl⟩ | ⟨mid, rfl, hr⟩
  · rcases mark_append hl with ⟨rest, hp, et⟩ | ⟨front, el, hb⟩
    · obtain ⟨y, hy, ey⟩ := iq l x (rest ++ q) (by simp [hp, List.append_assoc])
      exact ⟨y, hy, (by simpa [et, List.append_assoc] using eb.context (l ++ stretch x y ++ rest) q :
        Steps (l ++ stretch x y ++ (tail ++ q)) (l ++ stretch x y ++ (rest ++ q))).trans ey⟩
    · obtain ⟨y, hy, ey⟩ := ib front x tail hb
      exact ⟨y, hy, (by simpa [el, List.append_assoc] using ey.context p q :
        Steps (l ++ stretch x y ++ (tail ++ q)) (p ++ q)).trans eq⟩
  · obtain ⟨y, hy, ey⟩ := iq (p ++ mid) x r (by simp [hr, List.append_assoc])
    exact ⟨y, hy, (by simpa [List.append_assoc] using eb.context p (mid ++ stretch x y ++ r) :
      Steps (p ++ block ++ mid ++ stretch x y ++ r) (p ++ mid ++ stretch x y ++ r)).trans ey⟩

private theorem inflatable_pair (x : Letter) : Inflatable [x,x] := by
  let y := other x
  have ne : y ≠ x := other_ne x
  have first : Steps ([x,y,x,y,x] ++ [x]) [] :=
    .tail (Step.sandwich [x,y] [x] x y (Ne.symm ne))
      (.tail (Step.sandwich [] [] x y (Ne.symm ne)) (.refl []))
  intro p z q h
  match p with
  | [] =>
    change x :: x :: [] = z :: q at h
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    exact ⟨y, ne, first⟩
  | [v] =>
    change x :: x :: [] = v :: z :: q at h
    obtain ⟨rfl, hz⟩ := List.cons.inj h
    obtain ⟨rfl, rfl⟩ := List.cons.inj hz
    exact ⟨y, ne, steps_reverse first⟩
  | _ :: _ :: _ => simp at h

private theorem inflatable_sandwich (x y : Letter) (ne : x ≠ y) : Inflatable [x,y,x] := by
  have erase := alternate_erase x y ne 7 (by decide) (by decide)
  intro p z q h
  match p with
  | [] =>
    change x :: y :: x :: [] = z :: q at h
    obtain ⟨hz, hq⟩ := List.cons.inj h
    subst z; subst q
    exact ⟨y, Ne.symm ne, erase⟩
  | [v] =>
    change x :: y :: x :: [] = v :: z :: q at h
    obtain ⟨hv, ht⟩ := List.cons.inj h
    obtain ⟨hz, hq⟩ := List.cons.inj ht
    subst v; subst z; subst q
    exact ⟨x, ne, erase⟩
  | [u,v] =>
    change x :: y :: x :: [] = u :: v :: z :: q at h
    obtain ⟨hu, ht⟩ := List.cons.inj h
    obtain ⟨hv, ht⟩ := List.cons.inj ht
    obtain ⟨hz, hq⟩ := List.cons.inj ht
    subst u; subst v; subst z; subst q
    exact ⟨y, Ne.symm ne, erase⟩
  | _ :: _ :: _ :: _ => simp at h

private theorem inflatable {s t : Word} (h : Steps s t) (empty : t = []) : Inflatable s := by
  induction h with
  | refl =>
    rw [empty]
    intro p x q h
    simp at h
  | tail step rest ih =>
    cases step with
    | pair p q x =>
      exact inflatable_context (.tail (Step.pair [] [] x) (.refl []))
        (inflatable_pair x) (ih empty) (empty ▸ rest)
    | sandwich p q x y ne =>
      exact inflatable_context (.tail (Step.sandwich [] [] x y ne) (.refl []))
        (inflatable_sandwich x y ne) (ih empty) (empty ▸ rest)

private theorem stretch_adj {prev : Option Letter} {l r : Word} {x y : Letter} (ne : y ≠ x)
    (adj : AdjFrom prev (l ++ x :: r)) : AdjFrom prev (l ++ stretch x y ++ r) := by
  induction l generalizing prev with
  | nil =>
    have xy : (some x : Option Letter) ≠ some y := fun h => ne (Option.some.inj h).symm
    have yx : (some y : Option Letter) ≠ some x := fun h => ne (Option.some.inj h)
    exact ⟨adj.1, Or.inr xy, Or.inr yx, Or.inr xy, Or.inr yx, adj.2⟩
  | cons v vs ih => exact ⟨adj.1, ih adj.2⟩

private theorem marked_survivor {s : Word} (p : Word) (x : Letter) (q : Word)
    (run : GapRun s (p ++ x :: q)) :
    ∃ l r : Word, s = l ++ x :: r ∧ ∀ y, y ≠ x →
      GapRun (l ++ stretch x y ++ r) (p ++ [x,x] ++ q) := by
  induction p generalizing s with
  | nil =>
    cases run with
    | @cons g r _ _ hg tail =>
      refine ⟨g, r, rfl, fun y ne => ?_⟩
      simpa only [stretch, List.append_assoc, List.cons_append, List.nil_append] using
        (GapRun.cons (x := x) hg
          (GapRun.cons (x := x) (gap := [y,x,y]) (.tail (Step.sandwich [] [] y x ne) (.refl [])) tail))
  | cons v vs ih =>
    cases run with
    | @cons g rest _ _ hg tail =>
      obtain ⟨l, r, hl, ht⟩ := ih tail
      refine ⟨g ++ v :: l, r, by simp [hl, List.append_assoc], fun y ne => ?_⟩
      simpa [List.append_assoc] using (GapRun.cons hg (ht y ne) :
        GapRun (g ++ v :: (l ++ stretch x y ++ r)) (v :: (vs ++ [x,x] ++ q)))

theorem Fits.duplicate {p q : Word} {x : Letter} {budget : Nat} (h : Fits (p ++ x :: q) budget) :
    Fits (p ++ [x,x] ++ q) (budget + 4) := by
  obtain ⟨s, hs, hf⟩ := h
  obtain ⟨l, r, eq, keep⟩ := marked_survivor p x q (steps_iff_gapRun.mp hf.keep)
  obtain ⟨y, ne, erase⟩ := inflatable hf.erase rfl l x r eq
  refine ⟨l ++ stretch x y ++ r, ?_, stretch_adj ne (eq ▸ hf.adj), (keep y ne).steps, erase⟩
  rw [eq] at hs
  simp only [stretch, List.length_append, List.length_cons, List.length_nil] at hs ⊢
  omega

def RunCost (t : Word) : Nat := t.length + 3 * repeats t

private theorem repeatsAfter_duplicate (prev : Letter) (p q : Word) (x : Letter) :
    repeatsAfter prev (p ++ [x,x] ++ q) = repeatsAfter prev (p ++ x :: q) + 1 := by
  induction p generalizing prev with
  | nil => simp [repeatsAfter]; omega
  | cons y ys ih =>
    simp only [List.cons_append, repeatsAfter, ih y]
    omega

theorem runCost_duplicate (p q : Word) (x : Letter) :
    RunCost (p ++ [x,x] ++ q) = RunCost (p ++ x :: q) + 4 := by
  have rep : repeats (p ++ [x,x] ++ q) = repeats (p ++ x :: q) + 1 := by
    cases p with
    | nil => simp [repeats, repeatsAfter]; omega
    | cons y ys => exact repeatsAfter_duplicate y ys q x
  simp only [RunCost, rep, List.length_append, List.length_cons, List.length_nil]
  omega

theorem Optimal.duplicate_runCost {p q : Word} {x : Letter}
    (h : Optimal (p ++ x :: q) (RunCost (p ++ x :: q))) :
    Optimal (p ++ [x,x] ++ q) (RunCost (p ++ [x,x] ++ q)) := by
  rw [runCost_duplicate]
  refine ⟨h.1.duplicate, fun _ hf => ?_⟩
  have bound := run_lower_bound hf.adj hf.keep
  change RunCost (p ++ [x,x] ++ q) ≤ _ at bound
  rwa [runCost_duplicate] at bound

inductive RunInflation : Word → Word → Prop where
  | refl (t : Word) : RunInflation t t
  | dup {s p q : Word} {x : Letter} : RunInflation s (p ++ x :: q) → RunInflation s (p ++ [x,x] ++ q)

theorem RunInflation.defect_bound {s t : Word} (h : RunInflation s t) (d : Nat)
    (seed : Fits s (RunCost s + d)) : Fits t (RunCost t + d) := by
  induction h with
  | refl => exact seed
  | dup _ ih => rw [runCost_duplicate]; simpa [Nat.add_right_comm] using ih.duplicate

theorem RunInflation.preserves_tightness {s t : Word} (h : RunInflation s t)
    (seed : Fits s (RunCost s)) : Optimal t (RunCost t) := by
  refine ⟨by simpa using h.defect_bound 0 (by simpa using seed), fun _ hf => ?_⟩
  exact run_lower_bound hf.adj hf.keep

private theorem repeatsAfter_zero {p : Letter} {w : Word} (h : AdjFrom (some p) w) :
    repeatsAfter p w = 0 := by
  induction w generalizing p with
  | nil => rfl
  | cons x xs ih =>
    have ne : p ≠ x := fun eq => h.1.elim (by simp) (fun hn => hn (congrArg some eq))
    simp [repeatsAfter, ne, ih h.2]

theorem runCost_of_protected {t : Word} (h : AdjFrom none t) : RunCost t = t.length := by
  cases t with
  | nil => rfl
  | cons x xs => simp [RunCost, repeats, repeatsAfter_zero h.2]

theorem RunInflation.cost_balance {s t : Word} (h : RunInflation s t) :
    RunCost t + 4 * s.length = RunCost s + 4 * t.length := by
  induction h with
  | refl => rfl
  | dup _ ih =>
    rw [runCost_duplicate]
    simp only [List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

theorem RunInflation.erasable_skeleton_optimal {s t : Word} (h : RunInflation s t)
    (protectedS : AdjFrom none s) (erase : Steps s []) : Optimal t (4 * t.length - 3 * s.length) := by
  have cost := runCost_of_protected protectedS
  have balance := h.cost_balance
  have eq : RunCost t = 4 * t.length - 3 * s.length := by omega
  rw [← eq]
  exact h.preserves_tightness ⟨s, by omega, protectedS, .refl _, erase⟩

end LeanProofs.Research.ProtectedEraser
