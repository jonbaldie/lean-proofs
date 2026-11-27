import LeanProofs.Research.DirectedCompletion.Reduction
import LeanProofs.Research.DirectedCompletion.Instance
import LeanProofs.Research.DirectedCompletion.Saturation
import LeanProofs.Research.DirectedCompletion.Solver

namespace DirectedCompletion.Betweenness

theorem betweenness_reduction (k : Nat) (hk : 4 ≤ k) (cs : List (Triple n)) :
    let N := reducedOrder k cs
    let G := reducedEdge k cs
    Simple G ∧ Avoid k G (List.range N) ∧
      (Feasible k G (List.range N) ↔ Satisfiable cs) ∧
      N ≤ n + 4 * (n*(n*n) + cs.length*2) + (k-4) := by
  obtain ⟨yes,safe⟩ := lift_instance k hk cs
  exact ⟨coneList_simple _ (graph_simple _),safe.mpr (graph_promise _),
    yes.trans (reduction_four cs),order_bound k cs⟩

private def differentMiddles : List (Triple 3) :=
  [⟨0,1,2,by decide,by decide,by decide⟩, ⟨0,2,1,by decide,by decide,by decide⟩]

private theorem differentMiddles_unsatisfiable : ¬ Satisfiable differentMiddles := by
  rintro ⟨r,tour,tr,mid⟩
  have one := mid _ (List.Mem.head _ : _ ∈ differentMiddles)
  have two := mid _ (List.Mem.tail _ (.head _) : _ ∈ differentMiddles)
  change (r 0 1 ∧ r 1 2) ∨ (r 2 1 ∧ r 1 0) at one
  change (r 0 2 ∧ r 2 1) ∨ (r 1 2 ∧ r 2 0) at two
  have anti (i j : Fin 3) : ¬ (r i j ∧ r j i) :=
    (tour.both _ (List.mem_range.mpr i.isLt) _ (List.mem_range.mpr j.isLt)).mp
  have a := anti 1 2
  have b := anti 0 2
  have c := anti 0 1
  have d := tr 0 (by decide) 1 (by decide) 2 (by decide)
  have e := tr 0 (by decide) 2 (by decide) 1 (by decide)
  simp at a b c
  grind

/-- For every higher threshold the undirected obstruction test is strictly too weak. -/
theorem promised_counterexample (k : Nat) (hk : 4 ≤ k) :
    ∃ G : Rel Nat, Simple G ∧ Avoid k G (List.range (k + 39)) ∧
      ¬ Feasible k G (List.range (k + 39)) := by
  have size : vertexCount 3 (blocks 3 differentMiddles) = 43 := by decide
  have order : reducedOrder k differentMiddles = k + 39 := by
    unfold reducedOrder
    rw [size]
    omega
  obtain ⟨simple,safe,iff,_⟩ := betweenness_reduction k hk differentMiddles
  rw [order] at safe iff
  exact ⟨_,simple,safe,fun yes => differentMiddles_unsatisfiable (iff.mp yes)⟩

end DirectedCompletion.Betweenness
