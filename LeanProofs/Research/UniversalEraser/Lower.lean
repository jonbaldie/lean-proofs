import LeanProofs.Research.UniversalEraser.Gap
import LeanProofs.Research.UniversalEraser.Scale

namespace LeanProofs.Research.UniversalEraser

open LeanProofs.Results.EraserFork LeanProofs.Research.ProtectedEraser

/-- The final letter survives at index `i`, with no erasure condition on the suffix. -/
def Ends (s t : Word) (i : Nat) : Prop :=
  ∃ (pre post ts : Word) (x : Letter), pre.length = i ∧ s = pre ++ x :: post ∧
    t = ts ++ [x] ∧ Steps pre ts

theorem Ends.snoc_iff {s t : Word} {x : Letter} {i : Nat} :
    Ends s (t ++ [x]) i ↔
      ∃ pre post : Word, pre.length = i ∧ s = pre ++ x :: post ∧ Steps pre t := by
  constructor
  · rintro ⟨pre, post, ts, y, hi, hs, ht, hpre⟩
    obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp ht
    exact ⟨pre, post, hi, hs, hpre⟩
  · rintro ⟨pre, post, hi, hs, hpre⟩
    exact ⟨pre, post, t, x, hi, hs, rfl, hpre⟩

theorem GapRun.last_survivor {s ts : Word} {x : Letter} (run : GapRun s (ts ++ [x])) :
    ∃ pre post : Word, s = pre ++ x :: post ∧ Steps pre ts ∧ Steps post [] := by
  induction ts generalizing s with
  | nil =>
    cases run with
    | cons erase tail =>
      cases tail with
      | nil suffixErase => exact ⟨_, _, rfl, erase, suffixErase⟩
  | cons y ts ih =>
    cases run with
    | @cons gap rest _ _ erase tail =>
      obtain ⟨pre, post, rfl, before, after⟩ := ih tail
      refine ⟨gap ++ y :: pre, post, by simp, ?_, after⟩
      exact (Steps.context [] (y :: pre) erase).trans (by simpa using Steps.context [y] [] before)

private theorem Ends.letter_at {s t : Word} {x : Letter} {i : Nat}
    (h : Ends s (t ++ [x]) i) : s[i]? = some x := by
  obtain ⟨pre, post, rfl, rfl, _⟩ := Ends.snoc_iff.mp h
  simp

private theorem steps_has_endpoint {s t : Word} (hne : t ≠ []) (hs : Steps s t) :
    ∃ i, Ends s t i ∧ i < s.length := by
  obtain ⟨ts, x, rfl⟩ := (List.eq_nil_or_concat t).resolve_left hne
  rw [List.concat_eq_append] at hs ⊢
  obtain ⟨pre, post, rfl, keep, _⟩ := (steps_iff_gapRun.mp hs).last_survivor
  exact ⟨pre.length, Ends.snoc_iff.mpr ⟨pre, post, rfl, rfl, keep⟩, by simp⟩

private theorem missing_letter (u v : Option Letter) :
    ∃ x : Letter, u ≠ some x ∧ v ≠ some x := by
  refine ⟨choose u (v.getD .a), ?_, ?_⟩
  · rcases choose_prev u (v.getD .a) with rfl | h
    · simp
    · exact h
  · cases v with
    | none => simp
    | some y => exact fun h => choose_ne u y (Option.some.inj h).symm

private theorem short_gap {g : Word} (ha : AdjFrom none g) (he : Steps g []) (hl : g.length < 5) :
    g = [] ∨ ∃ left middle : Letter, g = [left, middle, left] := by
  cases he with
  | refl => exact Or.inl rfl
  | tail step rest =>
    have delta := protected_step_length ha step
    have small := small_steps_length rest (by omega)
    simp only [List.length_nil] at small
    cases step with
    | pair p q x => exact False.elim (adj_no_pair p q x ha)
    | sandwich p q left middle ne =>
      simp only [List.length_append] at small
      simp at hl
      have lp : p.length = 0 := by omega
      have lq : q.length = 0 := by omega
      exact Or.inr ⟨left, middle, by simp [List.length_eq_zero_iff.mp lp, List.length_eq_zero_iff.mp lq]⟩

private theorem protected_infix {pre g post : Word} (ha : AdjFrom none (pre ++ g ++ post)) :
    AdjFrom none g := by
  obtain ⟨p, h⟩ := adj_suffix pre (g ++ post) none (by simpa [List.append_assoc] using ha)
  have takePrefix (prev : Option Letter) (w : Word) : AdjFrom prev (w ++ post) → AdjFrom prev w := by
    induction w generalizing prev with
    | nil => exact fun _ => trivial
    | cons x w ih => exact fun h => ⟨h.1, ih _ h.2⟩
  have hg := takePrefix p g h
  cases g with
  | nil => trivial
  | cons x g => exact ⟨Or.inl rfl, hg.2⟩

private theorem adj_index {s : Word} (ha : AdjFrom none s) (k : Nat) {x : Letter}
    (h : s[k]? = some x) : s[k+1]? ≠ some x := by
  induction s generalizing k with
  | nil => simp at h
  | cons left s ih =>
    cases k with
    | zero =>
      have ax : left = x := by simpa using h
      subst left
      cases s with
      | nil => simp
      | cons middle s => simpa [AdjFrom, eq_comm] using ha.2.1
    | succ k =>
      have hs : AdjFrom none s := protected_infix (pre := [left]) (post := []) (by simpa using ha)
      exact ih hs k h

theorem first_endpoint_bound (s : Word) (ha : AdjFrom none s) :
    ∃ x : Letter, ∀ i, Ends s [x] i → 5 ≤ i := by
  obtain ⟨x, atZero, atThree⟩ := missing_letter s[0]? s[3]?
  refine ⟨x, fun i hi => ?_⟩
  have h : Ends s ([] ++ [x]) i := hi
  have letterAt := h.letter_at
  obtain ⟨pre, post, rfl, hs, erase⟩ := Ends.snoc_iff.mp h
  apply Nat.le_of_not_gt
  intro small
  have adj : AdjFrom none pre := protected_infix (pre := []) (post := x :: post) (by simpa [hs] using ha)
  rcases short_gap adj erase small with rfl | ⟨left, middle, rfl⟩
  · exact atZero letterAt
  · exact atThree letterAt

private theorem short_transition {s ts : Word} {x y : Letter} {i p : Nat}
    (ha : AdjFrom none s) (least : ∀ k, Ends s (ts ++ [y]) k → p ≤ k)
    (hi : Ends s ((ts ++ [y]) ++ [x]) i) (small : i ≤ p + 4) :
    ∃ k, Ends s (ts ++ [y]) k ∧ (i = k + 1 ∨ (i = k + 4 ∧ s[k+1]? = s[k+3]?)) := by
  obtain ⟨pre, post, rfl, rfl, keep⟩ := Ends.snoc_iff.mp hi
  obtain ⟨before, gap, rfl, hp, hg⟩ := (steps_iff_gapRun.mp keep).last_survivor
  have old : Ends ((before ++ y :: gap) ++ x :: post) (ts ++ [y]) before.length :=
    Ends.snoc_iff.mpr ⟨before, gap ++ x :: post, rfl, by simp, hp⟩
  have hk := least before.length old
  refine ⟨before.length, old, ?_⟩
  simp only [List.length_append, List.length_cons] at small ⊢
  have hgap : AdjFrom none gap := protected_infix (pre := before ++ [y]) (post := x :: post)
    (by simpa [List.append_assoc] using ha)
  rcases short_gap hgap hg (by omega) with rfl | ⟨left, middle, rfl⟩
  · exact Or.inl (by simp)
  · exact Or.inr ⟨by simp, by simp [List.append_assoc]⟩

/-- Some next letter moves every endpoint at least five positions past the least old endpoint. -/
theorem endpoint_increment {s t : Word} {p : Nat} (ha : AdjFrom none s)
    (hp : Ends s t p) (least : ∀ k, Ends s t k → p ≤ k) :
    ∃ x : Letter, ∀ i, Ends s (t ++ [x]) i → p + 5 ≤ i := by
  obtain ⟨pre, post, ts, y, hlen, hs, rfl, keep⟩ := hp
  have old : Ends s (ts ++ [y]) p := Ends.snoc_iff.mpr ⟨pre, post, hlen, hs, keep⟩
  have separated {k : Nat} (hk : Ends s (ts ++ [y]) k) : ¬ Ends s (ts ++ [y]) (k + 1) :=
    fun next => adj_index ha k hk.letter_at next.letter_at
  have candidates {x : Letter} {i : Nat} (hi : Ends s ((ts ++ [y]) ++ [x]) i)
      (small : i ≤ p + 4) :
      i = p + 1 ∨
      (i = p + 3 ∧ Ends s (ts ++ [y]) (p + 2)) ∨
      (i = p + 4 ∧ (Ends s (ts ++ [y]) (p + 3) ∨ s[p+1]? = s[p+3]?)) := by
    obtain ⟨k, hk, rfl | ⟨rfl, same⟩⟩ := short_transition ha least hi small
    · have lower := least k hk
      have skipped : k ≠ p + 1 := fun h => separated old (h ▸ hk)
      rcases (by omega : k = p ∨ k = p + 2 ∨ k = p + 3) with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨rfl, hk⟩)
      · exact Or.inr (Or.inr ⟨rfl, Or.inl hk⟩)
    · have lower := least k hk
      have eq : k = p := by omega
      subst k
      exact Or.inr (Or.inr ⟨rfl, Or.inr same⟩)
  by_cases distinct : Ends s (ts ++ [y]) (p + 2) ∧ s[p+1]? ≠ s[p+3]?
  · obtain ⟨x, missOne, missThree⟩ := missing_letter s[p+1]? s[p+3]?
    refine ⟨x, fun i hi => Nat.le_of_not_gt fun small => ?_⟩
    rcases candidates hi (by omega) with rfl | ⟨rfl, _⟩ | ⟨_, next | same⟩
    · exact missOne hi.letter_at
    · exact missThree hi.letter_at
    · exact separated distinct.1 next
    · exact distinct.2 same
  · obtain ⟨x, missOne, missFour⟩ := missing_letter s[p+1]? s[p+4]?
    refine ⟨x, fun i hi => Nat.le_of_not_gt fun small => ?_⟩
    rcases candidates hi (by omega) with rfl | ⟨rfl, oldTwo⟩ | ⟨rfl, _⟩
    · exact missOne hi.letter_at
    · have same : s[p+1]? = s[p+3]? := Classical.byContradiction fun ne => distinct ⟨oldTwo, ne⟩
      exact missOne (same.trans hi.letter_at)
    · exact missFour hi.letter_at

private theorem Ends.previous {s t : Word} {x : Letter} {i : Nat} (ht : t ≠ [])
    (hi : Ends s (t ++ [x]) i) : ∃ k, Ends s t k := by
  obtain ⟨pre, post, _, rfl, keep⟩ := Ends.snoc_iff.mp hi
  obtain ⟨k, ⟨before, after, ts, y, hk, rfl, rfl, hpre⟩, _⟩ := steps_has_endpoint ht keep
  exact ⟨k, before, after ++ x :: post, ts, y, hk, by simp, rfl, hpre⟩

private theorem least_endpoint {s t : Word} {i : Nat} (hi : Ends s t i) :
    ∃ p, Ends s t p ∧ ∀ k, Ends s t k → p ≤ k := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases earlier : ∃ j, j < i ∧ Ends s t j
    · obtain ⟨j, hj, he⟩ := earlier
      exact ih j hj he
    · exact ⟨i, hi, fun k hk => Nat.le_of_not_gt (fun h => earlier ⟨k, h, hk⟩)⟩

/-- For each positive length there is a target whose endpoints all have index at least five
times its length. -/
theorem exists_target_endpoint_bound {w : Word} (ha : AdjFrom none w) (n : Nat) (hn : 0 < n) :
    ∃ t : Word, t.length = n ∧ ∀ i, Ends w t i → 5 * n ≤ i := by
  cases n with
  | zero => omega
  | succ m =>
    induction m with
    | zero =>
      obtain ⟨x, hx⟩ := first_endpoint_bound w ha
      exact ⟨[x], rfl, hx⟩
    | succ m ih =>
      obtain ⟨t, ht, bound⟩ := ih (by omega)
      by_cases existsOld : ∃ i, Ends w t i
      · obtain ⟨i, hi⟩ := existsOld
        obtain ⟨p, hp, least⟩ := least_endpoint hi
        obtain ⟨x, hx⟩ := endpoint_increment ha hp least
        refine ⟨t ++ [x], by simp [ht], fun j hj => ?_⟩
        have := bound p hp
        have := hx j hj
        omega
      · have ne : t ≠ [] := List.length_pos_iff.mp (by omega)
        exact ⟨t ++ [.a], by simp [ht], fun _ hj => False.elim (existsOld (hj.previous ne))⟩

/-- A protected host covering all targets of length at most `n` has at least `5 * n + 1`
letters when `n` is positive. -/
theorem protected_covers_lower_bound {w : Word} {n : Nat}
    (ha : AdjFrom none w) (hc : Covers w n) (hn : 0 < n) : 5 * n + 1 ≤ w.length := by
  obtain ⟨t, ht, bound⟩ := exists_target_endpoint_bound ha n hn
  have ne : t ≠ [] := List.length_pos_iff.mp (by omega)
  obtain ⟨i, hi, hlen⟩ := steps_has_endpoint ne (hc t (Nat.le_of_eq ht))
  have := bound i hi
  omega

end LeanProofs.Research.UniversalEraser
