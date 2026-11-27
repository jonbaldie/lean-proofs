import LeanProofs.Research.DirectedCompletion.GadgetModel

namespace DirectedCompletion

namespace Gadget
abbrev Vertex := Fin 7
private abbrev allV := List.finRange 7
private abbrev Mask := Fin 128

private def selected (m : Mask) (v : Vertex) := m.val.testBit v.val
private def nodes (m : Mask) := allV.filter (selected m)

private def maskOf (f : Vertex → Bool) : Mask :=
  (BitVec.ofBoolListLE (List.ofFn f)).toFin.cast (by simp)

private theorem selected_maskOf (p : Vertex → Bool) (v : Vertex) :
    selected (maskOf p) v = p v := by
  change (BitVec.ofBoolListLE (List.ofFn p)).getLsbD v.val = p v
  rw [BitVec.getLsbD_ofBoolListLE]
  have h : v.val < (List.ofFn p).length := by simpa only [List.length_ofFn] using v.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.getElem_ofFn h

private theorem mem_nodes (m : Mask) (v : Vertex) : v ∈ nodes m ↔ selected m v := by
  simp [nodes, List.mem_finRange]

private theorem mem_maskOf (p : Vertex → Bool) (v : Vertex) : v ∈ nodes (maskOf p) ↔ p v := by
  rw [mem_nodes, selected_maskOf]

private def frontier (D : Rel Vertex) [DecidableRel D] (W L : List Vertex) : List Vertex :=
  W.filter fun y => decide (y ∉ L) && L.any (fun x => decide (D x y))

private theorem mem_frontier {D : Rel Vertex} [DecidableRel D] {W L : List Vertex} {y} :
    y ∈ frontier D W L ↔ y ∈ W ∧ y ∉ L ∧ ∃ x ∈ L, D x y := by
  simp [frontier, List.any_eq_true]

private def SmallCut (D : Rel Vertex) [DecidableRel D] (W L : List Vertex) : Prop :=
  L ≠ [] ∧ L ⊆ W ∧ (frontier D W L).length < 4 ∧
    ∃ y ∈ W, y ∉ L ∧ y ∉ frontier D W L

private instance {D : Rel Vertex} [DecidableRel D] {W L : List Vertex} :
    Decidable (SmallCut D W L) := by unfold SmallCut; infer_instance

private theorem strong_of_no_cut {D : Rel Vertex} [DecidableRel D] {W : List Vertex}
    (nd : W.Nodup) (large : 4 < W.length) (nc : ∀ m : Mask, ¬ SmallCut D W (nodes m)) :
    Strong 4 D W := by
  refine ⟨large, ?_⟩
  intro S few p a b
  obtain ⟨u, hu, us, pu⟩ := a
  obtain ⟨v, hv, vs, pv⟩ := b
  apply Classical.byContradiction
  intro noArc
  let m := maskOf (fun x => decide (x ∈ W ∧ x ∉ S ∧ p x = true))
  have hm {x} : x ∈ nodes m ↔ Side W S p true x := by
    simp [m, mem_maskOf, Side]
  have boundary : frontier D W (nodes m) ⊆ S := by
    intro y hy
    obtain ⟨wy, out, x, hx, edge⟩ := mem_frontier.mp hy
    by_cases sy : y ∈ S
    · exact sy
    · have py : p y = false := by
        cases h : p y <;> simp_all [Side]
      exact False.elim (noArc ⟨x, y, hm.mp hx, ⟨wy, sy, py⟩, edge⟩)
  apply nc m
  refine ⟨?_, fun _ hx => (hm.mp hx).1, ?_, v, hv, ?_, fun hf => vs (boundary hf)⟩
  · intro empty
    have h := hm.mpr ⟨hu, us, pu⟩
    simp [empty] at h
  · exact Nat.lt_of_le_of_lt (List.Nodup.length_le_of_subset (nd.filter _) boundary) few
  · intro h
    exact Bool.noConfusion ((hm.mp h).2.2.symm.trans pv)

private theorem not_strong_of_cut {D : Rel Vertex} [DecidableRel D] {A W L : List Vertex}
    (same : ∀ x, x ∈ A ↔ x ∈ W) (cut : SmallCut D A L) : ¬ Strong 4 D W := by
  rintro ⟨_, conn⟩
  obtain ⟨ne, sub, few, y, yA, yL, yF⟩ := cut
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil L ne
  let p := fun v => decide (v ∈ L)
  have xF : x ∉ frontier D A L := fun h => (mem_frontier.mp h).2.1 hx
  obtain ⟨u, v, hu, hv, arc⟩ := conn (frontier D A L) few p
    ⟨x, (same x).mp (sub hx), xF, by simp [p, hx]⟩
    ⟨y, (same y).mp yA, yF, by simp [p, yL]⟩
  apply hv.2.1
  apply mem_frontier.mpr
  have h₁ := hu.2.2
  have h₂ := hv.2.2
  simp [p] at h₁ h₂
  exact ⟨(same v).mpr hv.1, h₂, u, h₁, arc⟩

private def terminalArc (ab ac bc : Bool) (i j : Vertex) : Prop :=
  (i = 0 ∧ j = 1 ∧ ab) ∨ (i = 1 ∧ j = 0 ∧ !ab) ∨
  (i = 0 ∧ j = 2 ∧ ac) ∨ (i = 2 ∧ j = 0 ∧ !ac) ∨
  (i = 1 ∧ j = 2 ∧ bc) ∨ (i = 2 ∧ j = 1 ∧ !bc)

private def forcedArc (g : GadgetKind) (ab ac bc : Bool) (i j : Vertex) : Prop :=
  gadgetEdge g i j ∨ terminalArc ab ac bc i j

private def extension (g : GadgetKind) (ab ac bc : Bool) (i j : Vertex) : Prop :=
  forcedArc g ab ac bc i j ∨ (4 ≤ i.val ∧ i < j) ∨
  match g with
  | .acyclic =>
    (i = 3 ∧ j = 1 ∧ ab) ∨ (i = 1 ∧ j = 3 ∧ !ab) ∨
    (i = 3 ∧ j = 2 ∧ ac) ∨ (i = 2 ∧ j = 3 ∧ !ac)
  | .extreme => (i = 0 ∧ j = 3 ∧ ab) ∨ (i = 3 ∧ j = 0 ∧ !ab)

private instance {g ab ac bc} : DecidableRel (forcedArc g ab ac bc) := fun _ _ => by
  unfold forcedArc terminalArc
  infer_instance

private instance {g ab ac bc} : DecidableRel (extension g ab ac bc) := fun _ _ => by
  cases g <;> unfold extension <;> infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem forced_table (g : GadgetKind) :
    ∀ ab ac bc : Bool, ¬ GadgetOK g ab ac bc →
      ∀ m : Mask, ¬ SmallCut (forcedArc g ab ac bc) allV (nodes m) := by
  cases g <;> decide

-- Try each singleton hub, then each nonempty proper subset of the four outers.
private def candidates : List Mask := [16, 32, 64, 1, 2, 4, 8, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem extension_table (g : GadgetKind) :
    ∀ ab ac bc : Bool, GadgetOK g ab ac bc → ∀ w : Mask, 4 < (nodes w).length →
      candidates.any (fun m => decide (SmallCut (extension g ab ac bc) (nodes w) (nodes m))) = true := by
  cases g <;> decide

private theorem extension_completes (g : GadgetKind) (ab ac bc : Bool) :
    Completion (gadgetEdge g) (extension g ab ac bc) allV := by
  constructor
  · revert ab ac bc
    cases g <;> decide
  · revert ab ac bc
    cases g <;> decide
  · revert ab ac bc
    cases g <;> decide

private theorem extension_matches (g : GadgetKind) (ab ac bc : Bool) :
    (extension g ab ac bc 0 1 ↔ ab) ∧ (extension g ab ac bc 0 2 ↔ ac) ∧
      (extension g ab ac bc 1 2 ↔ bc) := by
  revert ab ac bc
  cases g <;> decide

private theorem extension_avoids {g : GadgetKind} {ab ac bc : Bool} (ok : GadgetOK g ab ac bc) :
    Avoid 4 (extension g ab ac bc) allV := by
  intro W nd _ strong
  let w := maskOf (fun x => decide (x ∈ W))
  have same : ∀ x, x ∈ nodes w ↔ x ∈ W := fun x => by simp [w, mem_maskOf]
  have large : 4 < (nodes w).length :=
    Nat.lt_of_lt_of_le strong.1 (nd.length_le_of_subset (fun _ hx => (same _).mpr hx))
  obtain ⟨m, _, cut⟩ := List.any_eq_true.mp (extension_table g ab ac bc ok w large)
  exact not_strong_of_cut same (of_decide_eq_true cut) strong

private theorem strong_mono {F D : Rel Vertex} {W : List Vertex} (le : ∀ x y, F x y → D x y)
    (h : Strong 4 F W) : Strong 4 D W := by
  refine ⟨h.1, ?_⟩
  intro S few p a b
  obtain ⟨x, y, hx, hy, arc⟩ := h.2 S few p a b
  exact ⟨x, y, hx, hy, le _ _ arc⟩

private theorem forced_subset {g : GadgetKind} {D : Rel Vertex} [DecidableRel D]
    (hc : Completion (gadgetEdge g) D allV) :
    ∀ x y, forcedArc g (decide (D 0 1)) (decide (D 0 2)) (decide (D 1 2)) x y → D x y := by
  intro x y h
  rcases h with edge | term
  · exact ((hc.both _ (List.mem_finRange _) _ (List.mem_finRange _)).mpr edge).1
  · have rev {u v : Vertex} (ne : u ≠ v) (h : ¬ D u v) : D v u :=
      (hc.total _ (List.mem_finRange _) _ (List.mem_finRange _) ne).resolve_left h
    rcases term with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ |
      ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ <;> simp at h
    all_goals first | exact h | exact rev (by decide) h

end Gadget
open Gadget

theorem gadget_forces {g : GadgetKind} {D : Rel (Fin 7)}
    (hc : Completion (gadgetEdge g) D (List.finRange 7))
    (ha : Avoid 4 D (List.finRange 7)) : GadgetOK g (D 0 1) (D 0 2) (D 1 2) := by
  classical
  apply Classical.byContradiction
  intro bad
  have fail : ¬ GadgetOK g (decide (D 0 1)) (decide (D 0 2)) (decide (D 1 2)) := by
    simpa using bad
  have noCut := forced_table g _ _ _ fail
  have strong := strong_of_no_cut (List.nodup_finRange 7) (by decide) noCut
  exact ha _ (List.nodup_finRange 7) (fun _ h => h) (strong_mono (forced_subset hc) strong)

theorem gadget_extends (g : GadgetKind) (ab ac bc : Prop) (ok : GadgetOK g ab ac bc) :
    ∃ D, Completion (gadgetEdge g) D (List.finRange 7) ∧ Avoid 4 D (List.finRange 7) ∧
      (D 0 1 ↔ ab) ∧ (D 0 2 ↔ ac) ∧ (D 1 2 ↔ bc) := by
  classical
  refine ⟨extension g (decide ab) (decide ac) (decide bc), extension_completes ..,
    extension_avoids (by simpa using ok), ?_⟩
  simpa using extension_matches g (decide ab) (decide ac) (decide bc)

theorem gadget_promise (g : GadgetKind) : Avoid 4 (gadgetEdge g) (List.finRange 7) := by
  have ok : GadgetOK g True True True := by cases g <;> decide
  obtain ⟨D, hc, ha, _⟩ := gadget_extends g _ _ _ ok
  intro W nd sub strong
  apply ha W nd sub
  exact strong_mono (fun x y edge =>
    ((hc.both x (List.mem_finRange _) y (List.mem_finRange _)).mpr edge).1) strong

end DirectedCompletion
