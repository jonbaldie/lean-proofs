import LeanProofs.Research.CyclicGauge.Model

namespace LeanProofs.CyclicGauge

open Lean.Grind Std
open OrderedRing Field.IsOrdered

variable {n : Nat} {a : Fin n} {s : List (Gauge n)}

private def slack (s : List (Gauge n)) (x : Frame n) : List (Gauge n) :=
  s.filter fun g => decide (g.read x < (g.cap : Rat))

private theorem advance {x d : Frame n} (hx : Feasible a s x) (hd : d.p a = 0)
    (hstays : ∀ g ∈ s, g.read x = (g.cap : Rat) → g.read d = 0)
    (hcross : ∃ g ∈ s, 0 < g.read d) :
    ∃ r : Rat, 0 < r ∧ Feasible a s (x.move d r) ∧
      (slack s (x.move d r)).length < (slack s x).length := by
  let stopping := s.filter fun g => decide (0 < g.read d)
  let dist (g : Gauge n) : Rat := ((g.cap : Rat) - g.read x) / g.read d
  obtain ⟨g, hg, hpos⟩ := hcross
  have hmem : g ∈ stopping := List.mem_filter.mpr ⟨hg, by simpa using hpos⟩
  let first := stopping.minOn dist (List.ne_nil_of_mem hmem)
  have hfirst : first ∈ stopping := List.minOn_mem
  obtain ⟨hf, hfpos⟩ := List.mem_filter.mp hfirst
  have hfpos : 0 < first.read d := by simpa using hfpos
  have ht : first.read x < (first.cap : Rat) := by
    have hle := hx.2 first hf
    apply Classical.byContradiction
    intro h
    have he : first.read x = (first.cap : Rat) := by grind
    have := hstays first hf he
    grind
  have hr : 0 < dist first := by
    unfold dist
    rw [Field.div_eq_mul_inv]
    exact mul_pos (by grind) (inv_pos_iff.mpr hfpos)
  have hhit : first.read (x.move d (dist first)) = (first.cap : Rat) := by
    rw [Gauge.read_move]
    have he : dist first * first.read d = (first.cap : Rat) - first.read x :=
      Field.div_mul_cancel (by grind)
    grind
  refine ⟨dist first, hr, ⟨by simp [Frame.move, hx.1, hd, Semiring.add_zero], ?_⟩, ?_⟩
  · intro e he
    rw [Gauge.read_move]
    by_cases hpos : 0 < e.read d
    · have hm : e ∈ stopping := List.mem_filter.mpr ⟨he, by simpa using hpos⟩
      have hmin : dist first ≤ dist e := List.apply_minOn_le_of_mem hm
      have hd' := mul_le_mul_of_nonneg_right hmin (show 0 ≤ e.read d by grind)
      have heq : dist e * e.read d = (e.cap : Rat) - e.read x :=
        Field.div_mul_cancel (by grind)
      grind
    · have hle := hx.2 e he
      have := mul_nonpos_of_nonneg_of_nonpos (a := dist first) (b := e.read d)
        (by grind) (by grind)
      grind
  · have heq : slack s (x.move d (dist first)) =
        (slack s x).filter (fun e => decide (e.read (x.move d (dist first)) < (e.cap : Rat))) := by
      unfold slack
      rw [List.filter_filter]
      apply List.filter_congr
      intro e he
      have hle := hx.2 e he
      by_cases hs : e.read x = (e.cap : Rat)
      · have hd0 := hstays e he hs
        simp [Gauge.read_move, hs, hd0, Semiring.add_zero]
      · have hlt : e.read x < (e.cap : Rat) := by grind
        simp [hlt]
    rw [heq, List.length_filter_lt_length_iff_exists]
    exact ⟨first, List.mem_filter.mpr ⟨hf, by simpa using ht⟩, by simp [hhit]⟩

/-- A score with no interior chord peak can be improved to a pinned feasible frame. -/
theorem pinned_dominates {score : Frame n → Rat} (trap : Trapped a s)
    (convex : NoPeak a s score) {x : Frame n} (hx : Feasible a s x) :
    ∃ y : Frame n, Feasible a s y ∧ Pinned a s y ∧ score x ≤ score y := by
  generalize hlen : (slack s x).length = m
  induction m using Nat.strongRecOn generalizing x with
  | ind m ih =>
    by_cases hp : Pinned a s x
    · exact ⟨x, hx, hp, by grind⟩
    · classical
      unfold Pinned at hp
      obtain ⟨d, hd⟩ := Classical.not_forall.mp hp
      obtain ⟨ha, hd⟩ := Classical.not_imp.mp hd
      obtain ⟨hd, hn⟩ := Classical.not_imp.mp hd
      have hneg : d.neg ≠ Frame.zero := by
        intro h
        apply hn
        cases d with
        | mk p total =>
          simp only [Frame.neg, Frame.zero, Frame.mk.injEq] at h ⊢
          constructor
          · funext i
            have hi := congrFun h.1 i
            grind
          · have := h.2
            grind
      have hna : d.neg.p a = 0 := by simp [Frame.neg, ha]
      have hnd : ∀ g ∈ s, g.read x = (g.cap : Rat) → g.read d.neg = 0 := by
        intro g hg he
        simp [Gauge.read_neg, hd g hg he]
      have cross (v : Frame n) (hv : v.p a = 0) (hn : v ≠ Frame.zero) :
          ∃ g ∈ s, 0 < g.read v := by
        apply Classical.byContradiction
        intro h
        apply hn
        apply trap v hv
        intro e he
        apply Classical.byContradiction
        intro he'
        exact h ⟨e, he, by grind⟩
      obtain ⟨l, hl, hleft, hls⟩ := advance hx hna hnd (cross _ hna hneg)
      obtain ⟨r, hr, hright, hrs⟩ := advance hx ha hd (cross _ ha hn)
      rcases convex x d l r hl hr hleft hright with h | h
      · obtain ⟨y, hy, hyp, hw⟩ := ih _ (by omega) hleft rfl
        exact ⟨y, hy, hyp, by grind⟩
      · obtain ⟨y, hy, hyp, hw⟩ := ih _ (by omega) hright rfl
        exact ⟨y, hy, hyp, by grind⟩

end LeanProofs.CyclicGauge
