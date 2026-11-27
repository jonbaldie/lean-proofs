import LeanProofs.Research.UniversalEraser.OddRows

namespace LeanProofs.Research.UniversalEraser.Odd

open LeanProofs.Results.EraserFork LeanProofs.Research.ProtectedEraser

private theorem append_steps {s p t q : Word} (h : Steps s p) (g : Steps t q) :
    Steps (s ++ t) (p ++ q) :=
  (by simpa using Steps.context [] t h : Steps (s ++ t) (p ++ t)).trans
    (by simpa using Steps.context p [] g)

private theorem offset_bound {k j : Nat} {row : List Nat} (h : row ∈ rows k) (hj : j ∈ row) :
    j ≤ 10 := by
  unfold rows at h
  split at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;>
    rcases h with rfl | rfl | rfl | rfl | rfl <;> simp at hj <;> omega

private def RowAt (s t : Word) : Prop :=
  ∃ row ∈ rows t.length, ∀ j ∈ row, Steps (s.take (5*t.length-5+j)) t

private theorem start {s t : Word} (h : initialOK (s.take 25)) (len : t.length = 4) : RowAt s t := by
  have mem := target_mem t
  rw [len] at mem
  obtain ⟨row, hr, ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp h t mem)
  refine ⟨row, len ▸ hr, fun j hj => ?_⟩
  have step := keep_sound (List.all_eq_true.mp ok j hj)
  have bound := offset_bound hr hj
  simpa [len, List.take_take, Nat.min_eq_left (show 15+j ≤ 25 by omega)] using step

private theorem extend {s t : Word} (x : Letter) (len : 4 ≤ t.length)
    (h : transferOK ((s.drop (5*t.length-5)).take 15) t.length) (a : RowAt s t) :
    RowAt s (t ++ [x]) := by
  obtain ⟨row, hr, ok⟩ := a
  obtain ⟨newRow, hn, next⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h row hr) x
    (by cases x <;> decide))
  refine ⟨newRow, by simpa using hn, fun j hj => ?_⟩
  obtain ⟨i, hi, yes⟩ := List.any_eq_true.mp (List.all_eq_true.mp next j hj)
  have ⟨order, ready⟩ := Bool.and_eq_true_iff.mp yes
  have le := of_decide_eq_true order
  have bound := offset_bound hn hj
  have part := keep_sound ready
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop] at part
  have joined := append_steps (ok i hi) part
  rw [← List.take_add] at joined
  simpa only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
    show 5*(t.length+1)-5+j = 5*t.length-5+i+(5+j-i) by omega] using joined

/-- The first four target letters fix a row. Each next target letter preserves one whole row. -/
private theorem prefix_rows {s : Word} {n : Nat} (init : initialOK (s.take 25))
    (advance : ∀ k, 4 ≤ k → k < n-3 → transferOK ((s.drop (5*k-5)).take 15) k)
    (t : Word) (lo : 4 ≤ t.length) (hi : t.length ≤ n-3) : RowAt s t := by
  by_cases eq : t.length = 4
  · exact start init eq
  · have ne : t ≠ [] := by rintro rfl; simp at lo
    obtain ⟨u,x,hu⟩ := (List.eq_nil_or_concat t).resolve_left ne
    rw [List.concat_eq_append] at hu
    subst t
    have before : 4 ≤ u.length := by simp at lo eq; omega
    have after : u.length < n-3 := by simp at hi; omega
    exact extend x before (advance _ before after)
      (prefix_rows init advance u before (by omega))
termination_by t.length
decreasing_by simp_all

theorem cover_from_rows {s : Word} {n : Nat} (size : 7 ≤ n) (odd : n%2=1)
    (init : initialOK (s.take 25))
    (advance : ∀ k, 4 ≤ k → k < n-3 → transferOK ((s.drop (5*k-5)).take 15) k)
    (finish : finishOK (s.drop (5*(n-3)-5))) : Covers s n := by
  intro w hw
  apply reach_from_top_two (n := n) (d := n-w.length) (w := w) ?_ (by omega)
  intro t hi near
  let k := n-3
  let pre := t.take k
  let tail := t.drop k
  have preLen : pre.length = k := by simp [pre, Nat.min_eq_left (show k ≤ t.length by dsimp [k]; omega)]
  have tailLen : tail.length = 2 ∨ tail.length = 3 := by dsimp [tail,k]; simp; omega
  obtain ⟨row, hr, ok⟩ := prefix_rows init advance pre (by rw [preLen]; dsimp [k]; omega) (by rw [preLen]; exact Nat.le_refl _)
  have even : pre.length % 2 = 0 := by rw [preLen]; dsimp [k]; omega
  have hr4 : row ∈ rows 4 := by simpa [rows, even] using hr
  have mem : tail ∈ targets 2 ++ targets 3 := by
    have m := target_mem tail
    rcases tailLen with h | h <;> rw [h] at m
    · exact List.mem_append_left _ m
    · exact List.mem_append_right _ m
  obtain ⟨i, hi, accepted⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp finish row hr4) tail mem)
  have endRun := keep_sound accepted
  have left := ok i hi
  rw [preLen] at left
  rw [List.drop_drop] at endRun
  have joined := append_steps left endRun
  rwa [List.take_append_drop, show pre ++ tail = t from List.take_append_drop ..] at joined

end LeanProofs.Research.UniversalEraser.Odd
