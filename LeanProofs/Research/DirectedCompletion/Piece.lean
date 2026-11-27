import LeanProofs.Research.DirectedCompletion.Assembly
import LeanProofs.Research.DirectedCompletion.Gadgets

namespace DirectedCompletion.Betweenness

private theorem completion_pull {A B : Type} {G D : Rel A} {H E : Rel B}
    {U : List A} {T : List B} (f : A → B) (g : B → A)
    (inv : ∀ x ∈ U, g (f x) = x) (mem : ∀ x ∈ U, f x ∈ T)
    (graphEq : ∀ x ∈ U, ∀ y ∈ U, G x y ↔ H (f x) (f y))
    (arcEq : ∀ x ∈ U, ∀ y ∈ U, D x y ↔ E (f x) (f y))
    (comp : Completion H E T) : Completion G D U := by
  constructor
  · intro x hx d
    exact comp.loopless _ (mem _ hx) ((arcEq _ hx _ hx).mp d)
  · intro x hx y hy ne
    have df : f x ≠ f y := fun h => ne ((inv x hx).symm.trans ((congrArg g h).trans (inv y hy)))
    exact (comp.total _ (mem _ hx) _ (mem _ hy) df).imp (arcEq x hx y hy).mpr (arcEq y hy x hx).mpr
  · intro x hx y hy
    rw [arcEq x hx y hy, arcEq y hy x hx, graphEq x hx y hy]
    exact comp.both _ (mem _ hx) _ (mem _ hy)

private theorem reverse_arc {G D : Rel V} {U : List V} (comp : Completion G D U)
    {x y : V} (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y) (noEdge : ¬ G x y) :
    D y x ↔ ¬ D x y := by
  have h := comp.both x hx y hy
  have t := comp.total x hx y hy ne
  grind

private theorem labels_agree {g : GadgetKind} {R : Rel Nat} {E : Rel (Fin 7)}
    (t : Triple n) (q : Nat) (bound : n ≤ q) (tour : Tournament n R)
    (hc : Completion (gadgetEdge g) E (List.finRange 7))
    (ab : E 0 1 ↔ R t.a t.b) (ac : E 0 2 ↔ R t.a t.c) (bc : E 1 2 ↔ R t.b t.c) :
    Agrees (fun x y => E (localIndex t q x) (localIndex t q y)) R (terminals t) := by
  let a := t.a.val
  let b := t.b.val
  let c := t.c.val
  have hab : a ≠ b := fun e => t.ab (Fin.ext e)
  have hac : a ≠ c := fun e => t.ac (Fin.ext e)
  have hbc : b ≠ c := fun e => t.bc (Fin.ext e)
  have towards {i j : Fin 7} {x y : Nat} (hi : i.val < 3) (hj : j.val < 3) (ij : i ≠ j)
      (hx : x < n) (hy : y < n) (xy : x ≠ y) (same : E i j ↔ R x y) : E j i ↔ R y x := by
    rw [reverse_arc hc (List.mem_finRange _) (List.mem_finRange _) ij (gadget_terminals hi hj),
      reverse_arc tour (List.mem_range.mpr hx) (List.mem_range.mpr hy) xy id, same]
  have ba := towards (by decide) (by decide) (by decide) t.a.isLt t.b.isLt hab ab
  have ca := towards (by decide) (by decide) (by decide) t.a.isLt t.c.isLt hac ac
  have cb := towards (by decide) (by decide) (by decide) t.b.isLt t.c.isLt hbc bc
  have aidx : localIndex t q t.a = 0 := index_label t bound 0
  have bidx : localIndex t q t.b = 1 := index_label t bound 1
  have cidx : localIndex t q t.c = 2 := index_label t bound 2
  have diag {i : Fin 7} {x : Nat} (hx : x < n) :
      E i i ↔ R x x := by simp [hc.loopless _ (List.mem_finRange _),tour.loopless _ (List.mem_range.mpr hx)]
  intro x hx y hy
  simp only [terminals,List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    simp only [aidx,bidx,cidx] <;>
    first | assumption | exact diag t.a.isLt | exact diag t.b.isLt | exact diag t.c.isLt

theorem piece_extends {R : Rel Nat} (p : Block n) (bs : List (Block n))
    (tour : Tournament n R) (ok : Accepts R p) :
    let q := vertexCount n bs
    ∃ DR, Completion (graph (p::bs)) DR (piece p.2 q) ∧ Avoid 4 DR (piece p.2 q) ∧
      Agrees DR R (terminals p.2) := by
  intro q
  have bound : n ≤ q := Nat.le_add_right ..
  obtain ⟨E, comp, avoid, ab, ac, bc⟩ := gadget_extends p.1 _ _ _ ok
  let f := localIndex p.2 q
  let g := label p.2 q
  have inv : ∀ x ∈ piece p.2 q, g (f x) = x := fun _ hx => label_index p.2 bound hx
  have mem : ∀ x ∈ piece p.2 q, f x ∈ List.finRange 7 := fun _ _ => List.mem_finRange _
  refine ⟨fun x y => E (f x) (f y), completion_pull f g inv mem (graph_right p bs)
    (fun _ _ _ _ => Iff.rfl) comp, ?_, labels_agree p.2 q bound tour comp ab ac bc⟩
  exact avoid_transfer f g inv mem (fun _ _ _ _ => id) avoid

theorem piece_forces {D : Rel Nat} (p : Block n) (bs : List (Block n))
    (hc : Completion (graph (p::bs)) D (piece p.2 (vertexCount n bs)))
    (ha : Avoid 4 D (piece p.2 (vertexCount n bs))) : Accepts D p := by
  let q := vertexCount n bs
  have bound : n ≤ q := Nat.le_add_right ..
  let f := label p.2 q
  let g := localIndex p.2 q
  have inv : ∀ i ∈ List.finRange 7, g (f i) = i := fun i _ => index_label p.2 bound i
  have mem : ∀ i ∈ List.finRange 7, f i ∈ piece p.2 q := fun i _ => label_mem p.2 q i
  have geq (x : Fin 7) (hx : x ∈ List.finRange 7) (y : Fin 7) (hy : y ∈ List.finRange 7) :
      gadgetEdge p.1 x y ↔ graph (p::bs) (f x) (f y) := by
    have h := (graph_right p bs (f x) (mem x hx) (f y) (mem y hy)).symm
    simpa only [show vertexCount n bs = q from rfl, ← show g = localIndex p.2 q from rfl,
      inv _ hx, inv _ hy] using h
  let E : Rel (Fin 7) := fun i j => D (f i) (f j)
  have cE : Completion (gadgetEdge p.1) E (List.finRange 7) :=
    completion_pull f g inv mem geq (fun _ _ _ _ => Iff.rfl) hc
  have aE : Avoid 4 E (List.finRange 7) := avoid_transfer f g inv mem (fun _ _ _ _ => id) ha
  exact gadget_forces cE aE

theorem piece_promise (p : Block n) (bs : List (Block n)) :
    Avoid 4 (graph (p::bs)) (piece p.2 (vertexCount n bs)) := by
  let q := vertexCount n bs
  have bound : n ≤ q := Nat.le_add_right ..
  exact avoid_transfer (localIndex p.2 q) (label p.2 q) (fun _ hx => label_index _ bound hx)
    (fun _ _ => List.mem_finRange _) (fun x hx y hy => (graph_right p bs x hx y hy).mp)
    (gadget_promise p.1)

end DirectedCompletion.Betweenness
