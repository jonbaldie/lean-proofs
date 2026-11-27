import LeanProofs.Research.UniversalEraser.Lower

namespace LeanProofs.Research.UniversalEraser

open LeanProofs.Results.EraserFork LeanProofs.Research.ProtectedEraser

abbrev TopCovers (s : Word) (n : Nat) := ∀ t : Word, t.length = n → Steps s t

theorem steps_reverse {s t : Word} (h : Steps s t) : Steps s.reverse t.reverse := by
  induction h with
  | refl => exact .refl _
  | tail step _ ih =>
    apply Steps.tail _ ih
    cases step with
    | pair p q x => simpa [List.append_assoc] using Step.pair q.reverse p.reverse x
    | sandwich p q x y h => simpa [List.append_assoc] using Step.sandwich q.reverse p.reverse x y h

theorem topCovers_reverse {s : Word} {n : Nat} (hc : TopCovers s n) : TopCovers s.reverse n := by
  intro t ht
  simpa using steps_reverse (hc t.reverse (by simpa using ht))

private theorem protected_of_no_pair (s : Word)
    (h : ∀ (p q : Word) (x : Letter), s ≠ p ++ [x,x] ++ q) : AdjFrom none s := by
  induction s with
  | nil => trivial
  | cons x t ih =>
    have tail := ih (fun p q z eq => h (x :: p) q z (congrArg (x :: ·) eq))
    cases t with
    | nil => exact ⟨Or.inl rfl, trivial⟩
    | cons y ys =>
      have ne : x ≠ y := by rintro rfl; exact h [] ys x rfl
      exact ⟨Or.inl rfl, Or.inr (fun e => ne (Option.some.inj e)), tail.2⟩

theorem protected_reverse {s : Word} (h : AdjFrom none s) : AdjFrom none s.reverse := by
  apply protected_of_no_pair
  intro p q x e
  apply adj_no_pair q.reverse p.reverse x
  have rev := congrArg List.reverse e
  have eq : s = q.reverse ++ [x,x] ++ p.reverse := by simpa [List.append_assoc] using rev
  exact eq ▸ h

/-- A specified target letter cuts a reduction into independent left and right reductions. -/
theorem GapRun.split_middle {s u v : Word} {x : Letter} (h : GapRun s (u ++ x :: v)) :
    ∃ p q : Word, s = p ++ x :: q ∧ Steps p u ∧ Steps q v := by
  induction u generalizing s with
  | nil =>
    cases h with
    | cons erase tail => exact ⟨_, _, rfl, erase, tail.steps⟩
  | cons y u ih =>
    cases h with
    | @cons g rest _ _ erase tail =>
      obtain ⟨p, q, rfl, hp, hq⟩ := ih tail
      refine ⟨g ++ y :: p, q, by simp, ?_, hq⟩
      exact (Steps.context [] (y :: p) erase).trans (by simpa using Steps.context [y] [] hp)

theorem middle_endpoint {s t v : Word} {x : Letter} (h : Steps s (t ++ x :: v.reverse)) :
    ∃ i, Ends s (t ++ [x]) i ∧ Ends s.reverse (v ++ [x]) (s.length - 1 - i) ∧ i < s.length := by
  obtain ⟨p, q, rfl, hp, hq⟩ := (steps_iff_gapRun.mp h).split_middle
  refine ⟨p.length, Ends.snoc_iff.mpr ⟨p, q, rfl, rfl, hp⟩, Ends.snoc_iff.mpr ?_, by simp⟩
  exact ⟨q.reverse, p.reverse, by simp, by simp, by simpa using steps_reverse hq⟩

theorem endpoint_available {s t : Word} {n : Nat} (hc : TopCovers s n)
    (ht : t ≠ []) (hk : t.length ≤ n) : ∃ i, Ends s t i := by
  obtain ⟨u, x, rfl⟩ := (List.eq_nil_or_concat t).resolve_left ht
  rw [List.concat_eq_append] at *
  let tail := List.replicate (n - (u ++ [x]).length) Letter.a
  have h := hc (u ++ x :: tail) (by simp [tail] at *; omega)
  obtain ⟨p, q, rfl, hp, _⟩ := (steps_iff_gapRun.mp h).split_middle
  exact ⟨p.length, Ends.snoc_iff.mpr ⟨p, q, rfl, rfl, hp⟩⟩

private noncomputable def firstEnd (s t : Word) : Nat := by
  classical
  exact if h : ∃ p, Ends s t p ∧ ∀ k, Ends s t k → p ≤ k then h.choose else s.length

private theorem firstEnd_spec {s t : Word} (h : ∃ i, Ends s t i) :
    Ends s t (firstEnd s t) ∧ ∀ i, Ends s t i → firstEnd s t ≤ i := by
  obtain ⟨i, hi⟩ := h
  have existsLeast := least_endpoint hi
  simpa [firstEnd, existsLeast] using existsLeast.choose_spec

private def hardest (score : Letter → Nat) : Letter :=
  if score .a ≥ score .b then (if score .a ≥ score .c then .a else .c)
  else (if score .b ≥ score .c then .b else .c)

private theorem hardest_max (score : Letter → Nat) (x : Letter) :
    score x ≤ score (hardest score) := by
  unfold hardest
  split <;> split <;> cases x <;> omega

/-- Choose a letter whose earliest possible endpoint is latest among the three choices. -/
noncomputable def hardWord (s : Word) : Nat → Word
  | 0 => []
  | k + 1 =>
    let t := hardWord s k
    t ++ [hardest (fun x => firstEnd s (t ++ [x]))]

theorem hardWord_length (s : Word) (k : Nat) : (hardWord s k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [hardWord, ih]

noncomputable def hardPos (s : Word) (k : Nat) : Nat := firstEnd s (hardWord s k)

theorem hard_end {s : Word} {n k : Nat} (hc : TopCovers s n) (hk : 0 < k) (hkn : k ≤ n) :
    Ends s (hardWord s k) (hardPos s k) := by
  apply (firstEnd_spec (endpoint_available hc ?_ ?_)).1
  · exact List.length_pos_iff.mp (by simpa [hardWord_length] using hk)
  · simpa [hardWord_length] using hkn

theorem hard_least {s : Word} {k i : Nat} (he : Ends s (hardWord s k) i) : hardPos s k ≤ i :=
  (firstEnd_spec ⟨i, he⟩).2 i he

theorem hard_next_le {s : Word} {n k : Nat} (hc : TopCovers s n) (hk : k < n) (x : Letter) :
    ∃ i, Ends s (hardWord s k ++ [x]) i ∧ i ≤ hardPos s (k+1) := by
  let t := hardWord s k
  have h := endpoint_available (t := t ++ [x]) hc (by simp) (by simp [t, hardWord_length]; omega)
  exact ⟨_, (firstEnd_spec h).1, hardest_max (fun y => firstEnd s (t ++ [y])) x⟩

theorem hard_advance {s : Word} {n k : Nat} (ha : AdjFrom none s) (hc : TopCovers s n)
    (hk : 0 < k) (hkn : k < n) : hardPos s k + 5 ≤ hardPos s (k+1) := by
  obtain ⟨x, hx⟩ := endpoint_increment ha (hard_end hc hk (Nat.le_of_lt hkn)) (fun _ => hard_least)
  obtain ⟨i, hi, latest⟩ := hard_next_le hc hkn x
  exact Nat.le_trans (hx i hi) latest

theorem hard_bound {s : Word} {n k : Nat} (ha : AdjFrom none s) (hc : TopCovers s n)
    (hk : 0 < k) (hkn : k ≤ n) : 5*k ≤ hardPos s k := by
  induction k with
  | zero => contradiction
  | succ k ih =>
    cases k with
    | zero =>
      obtain ⟨x, hx⟩ := first_endpoint_bound s ha
      obtain ⟨i, hi, latest⟩ := hard_next_le (k := 0) hc (by omega) x
      exact Nat.le_trans (hx i hi) latest
    | succ k =>
      have := ih (by omega) (by omega)
      have := hard_advance (k := k+1) ha hc (by omega) (by omega)
      omega

end LeanProofs.Research.UniversalEraser
