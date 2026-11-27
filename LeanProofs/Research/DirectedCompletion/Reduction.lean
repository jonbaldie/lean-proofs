import LeanProofs.Research.DirectedCompletion.Piece
import LeanProofs.Research.DirectedCompletion.Order

namespace DirectedCompletion.Betweenness

private theorem restrict_completion {G F D : Rel V} {U T : List V}
    (h : Completion G D U) (sub : T ⊆ U) (same : Agrees G F T) : Completion F D T :=
  ⟨fun _ hx => h.loopless _ (sub hx), fun _ hx _ hy => h.total _ (sub hx) _ (sub hy),
    fun x hx y hy => (h.both _ (sub hx) _ (sub hy)).trans (same x hx y hy)⟩

private theorem terminals_inside (bs : List (Block n)) : List.range n ⊆ vertexList n bs := by
  intro x hx
  exact List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp hx) (Nat.le_add_right ..))

private theorem overlap (p : Block n) (bs : List (Block n)) :
    ∀ x ∈ vertexList n bs, x ∈ piece p.2 (vertexCount n bs) → x ∈ terminals p.2 :=
  fun _ hx hy => piece_old _ (List.mem_range.mp hx) hy

private theorem assembled_forces (bs : List (Block n)) {D : Rel Nat}
    (hc : Completion (graph bs) D (vertexList n bs)) (ha : Avoid 4 D (vertexList n bs)) :
    Tournament n D ∧ ∀ p ∈ bs, Accepts D p := by
  induction bs with
  | nil => exact ⟨hc,by simp⟩
  | cons p bs ih =>
    have old := restrict_completion hc (old_inside p bs) (graph_left p bs)
    have loc := restrict_completion hc (piece_inside p bs) (fun _ _ _ _ => Iff.rfl)
    have tail := ih old (fun W nd sub => ha W nd (List.Subset.trans sub (old_inside p bs)))
    refine ⟨tail.1, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | h
    · exact piece_forces b bs loc (fun W nd sub => ha W nd (List.Subset.trans sub (piece_inside b bs)))
    · exact tail.2 _ h

private theorem assembled_extends (bs : List (Block n)) {R : Rel Nat}
    (tour : Tournament n R) (tr : TransitiveOn R (List.range n)) (ok : ∀ p ∈ bs, Accepts R p) :
    ∃ D, Completion (graph bs) D (vertexList n bs) ∧ Avoid 4 D (vertexList n bs) ∧
      Agrees D R (List.range n) := by
  induction bs with
  | nil => exact ⟨R,tour,avoid_order tour.loopless tr (by decide),fun _ _ _ _ => Iff.rfl⟩
  | cons p bs ih =>
    obtain ⟨DL,cl,al,left⟩ := ih (fun b hb => ok b (.tail _ hb))
    obtain ⟨DR,cr,ar,right⟩ := piece_extends p bs tour (ok _ (.head ..))
    have cl' := restrict_completion cl (List.Subset.refl _) (fun x hx y hy => (graph_left p bs x hx y hy).symm)
    obtain ⟨D,comp,avoids,extL,_⟩ := glue_feasible (graph_simple (p::bs)) (split_cover p bs)
      (old_inside p bs) (piece_inside p bs) (overlap p bs) (by simp [terminals] : (terminals p.2).length < 4)
      (graph_cross p bs) cl' al cr ar (by
        intro x xl xr y yl yr
        have hx := overlap p bs x xl xr
        have hy := overlap p bs y yl yr
        exact (left x (List.mem_range.mpr (terminal_bound _ hx)) y (List.mem_range.mpr (terminal_bound _ hy))).trans
          (right x hx y hy).symm)
    exact ⟨D,comp,avoids,fun x hx y hy =>
      (extL x (terminals_inside _ hx) y (terminals_inside _ hy)).trans (left x hx y hy)⟩

theorem graph_promise (bs : List (Block n)) : Avoid 4 (graph bs) (vertexList n bs) := by
  induction bs with
  | nil => exact avoid_order (fun _ _ h => h) (fun _ _ _ _ _ _ h _ => h) (by decide)
  | cons p bs ih =>
    exact avoid_glue (split_cover p bs) (overlap p bs) (by simp [terminals] : (terminals p.2).length < 4)
      (graph_left p bs) (fun _ _ _ _ => Iff.rfl) (graph_cross p bs) ih (piece_promise p bs)

theorem reduction_four (cs : List (Triple n)) :
    Feasible 4 (graph (blocks n cs)) (vertexList n (blocks n cs)) ↔ Satisfiable cs := by
  constructor
  · rintro ⟨D,comp,avoids⟩
    obtain ⟨tour,ok⟩ := assembled_forces _ comp avoids
    exact ⟨D,tour,(blocks_iff cs tour).mp ok⟩
  · rintro ⟨R,tour,tr,between⟩
    obtain ⟨D,comp,avoids,_⟩ := assembled_extends _ tour tr ((blocks_iff cs tour).mpr ⟨tr,between⟩)
    exact ⟨D,comp,avoids⟩

theorem vertex_bound (cs : List (Triple n)) :
    (vertexList n (blocks n cs)).length ≤ n + 4*(n*(n*n) + cs.length*2) := by
  simp only [vertexList,List.length_range,vertexCount]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 4 (count_blocks cs)) n

end DirectedCompletion.Betweenness
