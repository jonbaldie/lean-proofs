import LeanProofs.Research.DirectedCompletion.Betweenness
import LeanProofs.Research.DirectedCompletion.Glue
import LeanProofs.Research.DirectedCompletion.Transport

namespace DirectedCompletion.Betweenness

def vertexCount (n : Nat) (bs : List (Block n)) := n + 4 * bs.length

def vertexList (n : Nat) (bs : List (Block n)) := List.range (vertexCount n bs)

def label (t : Triple n) (q : Nat) (i : Fin 7) : Nat :=
  if i = 0 then t.a else if i = 1 then t.b else if i = 2 then t.c else q + (i.val - 3)

def localIndex (t : Triple n) (q x : Nat) : Fin 7 :=
  if x = t.a then 0 else if x = t.b then 1 else if x = t.c then 2
  else ⟨3 + (x-q)%4, by omega⟩

def terminals (t : Triple n) : List Nat := [t.a,t.b,t.c]

def piece (t : Triple n) (q : Nat) : List Nat := (List.finRange 7).map (label t q)

private theorem label_cases (t : Triple n) (q : Nat) (i : Fin 7) :
    (i = 0 ∧ label t q i = t.a) ∨ (i = 1 ∧ label t q i = t.b) ∨
    (i = 2 ∧ label t q i = t.c) ∨ (3 ≤ i.val ∧ label t q i = q + (i.val - 3)) := by
  by_cases a : i = 0 <;> by_cases b : i = 1 <;> by_cases c : i = 2 <;>
    simp [label,a,b,c] <;> omega

theorem index_label (t : Triple n) {q : Nat} (bound : n ≤ q) (i : Fin 7) :
    localIndex t q (label t q i) = i := by
  have hab : t.a.val ≠ t.b.val := fun e => t.ab (Fin.ext e)
  have hac : t.a.val ≠ t.c.val := fun e => t.ac (Fin.ext e)
  have hbc : t.b.val ≠ t.c.val := fun e => t.bc (Fin.ext e)
  rcases label_cases t q i with ⟨rfl,e⟩ | ⟨rfl,e⟩ | ⟨rfl,e⟩ | ⟨h,e⟩
  · simp [e,localIndex]
  · simp [e,localIndex,Ne.symm hab]
  · simp [e,localIndex,Ne.symm hac,Ne.symm hbc]
  · rw [e]
    have ha : q + (i.val-3) ≠ t.a.val := by have := t.a.isLt; omega
    have hb : q + (i.val-3) ≠ t.b.val := by have := t.b.isLt; omega
    have hc : q + (i.val-3) ≠ t.c.val := by have := t.c.isLt; omega
    simp only [localIndex,ha,hb,hc,ite_false]
    apply Fin.ext
    dsimp
    omega

theorem label_mem (t : Triple n) (q : Nat) (i : Fin 7) : label t q i ∈ piece t q :=
  List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩

theorem label_index (t : Triple n) {q : Nat} (bound : n ≤ q) {x} (h : x ∈ piece t q) :
    label t q (localIndex t q x) = x := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  rw [index_label t bound]

theorem piece_old (t : Triple n) {q : Nat} {x} (old : x < q) (mem : x ∈ piece t q) :
    x ∈ terminals t := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  rcases label_cases t q i with ⟨_,e⟩ | ⟨_,e⟩ | ⟨_,e⟩ | ⟨_,e⟩ <;> simp_all [terminals] <;> omega

theorem terminal_bound (t : Triple n) {x} (h : x ∈ terminals t) : x < n := by
  simp only [terminals,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl | rfl | rfl
  · exact t.a.isLt
  · exact t.b.isLt
  · exact t.c.isLt

theorem terminal_index (t : Triple n) {q x : Nat} (h : x ∈ terminals t) :
    (localIndex t q x).val < 3 := by
  simp only [terminals,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl | rfl | rfl <;> unfold localIndex <;> (repeat' split) <;> first | decide | contradiction

private theorem label_private (t : Triple n) {q x : Nat} (lo : q ≤ x) (hi : x < q+4) :
    x ∈ piece t q := by
  let i : Fin 7 := ⟨3+(x-q), by omega⟩
  have id : label t q i = x := by
    have ne0 : i ≠ 0 := by simp [i,Fin.ext_iff] <;> omega
    have ne1 : i ≠ 1 := by simp [i,Fin.ext_iff] <;> omega
    have ne2 : i ≠ 2 := by simp [i,Fin.ext_iff] <;> omega
    simp [label,ne0,ne1,ne2,i]; omega
  exact id ▸ label_mem t q i

theorem split_cover (p : Block n) (bs : List (Block n)) :
    vertexList n (p::bs) ⊆ vertexList n bs ++ piece p.2 (vertexCount n bs) := by
  intro x hx
  rw [List.mem_append]
  by_cases h : x < vertexCount n bs
  · exact Or.inl (List.mem_range.mpr h)
  · apply Or.inr
    apply label_private p.2 (by omega)
    have hi := List.mem_range.mp hx
    simp [vertexCount] at *; omega

theorem old_inside (p : Block n) (bs : List (Block n)) : vertexList n bs ⊆ vertexList n (p::bs) := by
  intro x hx
  simp [vertexList, vertexCount] at *
  omega

theorem piece_inside (p : Block n) (bs : List (Block n)) :
    piece p.2 (vertexCount n bs) ⊆ vertexList n (p::bs) := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  apply List.mem_range.mpr
  rcases label_cases p.2 (vertexCount n bs) i with ⟨_,e⟩ | ⟨_,e⟩ | ⟨_,e⟩ | ⟨_,e⟩ <;>
    rw [e] <;> simp only [vertexCount,List.length_cons] <;>
    have := p.2.a.isLt <;> have := p.2.b.isLt <;> have := p.2.c.isLt <;> omega

def graph {n : Nat} : List (Block n) → Rel Nat
  | [] => fun _ _ => False
  | p :: bs => fun x y =>
    let q := vertexCount n bs
    if x < q ∧ y < q then graph bs x y
    else x ∈ piece p.2 q ∧ y ∈ piece p.2 q ∧
      gadgetEdge p.1 (localIndex p.2 q x) (localIndex p.2 q y)

instance graphDecidable {n} (bs : List (Block n)) (x y : Nat) : Decidable (graph bs x y) := by
  match bs with
  | [] => exact isFalse id
  | p::bs =>
    unfold graph
    dsimp only
    split
    · exact graphDecidable bs x y
    · infer_instance

theorem graph_simple (bs : List (Block n)) : Simple (graph bs) := by
  induction bs with
  | nil => exact ⟨fun h => h, fun _ h => h⟩
  | cons p bs ih =>
    constructor
    · intro x y xy
      by_cases h : x < vertexCount n bs ∧ y < vertexCount n bs
      · simpa [graph,h,h.1,h.2] using ih.symm (by simpa [graph,h] using xy : graph bs x y)
      · have h' : ¬(y < vertexCount n bs ∧ x < vertexCount n bs) := fun u => h u.symm
        simp only [graph,h,h',ite_false] at *
        exact ⟨xy.2.1,xy.1,(gadgetSimple p.1).symm xy.2.2⟩
    · intro x xx
      by_cases h : x < vertexCount n bs
      · exact ih.loopless x (by simpa [graph,h] using xx)
      · simp only [graph,h,false_and,ite_false] at xx
        exact (gadgetSimple p.1).loopless _ xx.2.2

theorem graph_terminals (bs : List (Block n)) {x y} (hx : x<n) (hy : y<n) : ¬ graph bs x y := by
  induction bs with
  | nil => exact id
  | cons p bs ih =>
    have a : x < vertexCount n bs := by unfold vertexCount; omega
    have b : y < vertexCount n bs := by unfold vertexCount; omega
    simpa [graph,a,b] using ih

theorem graph_left (p : Block n) (bs : List (Block n)) :
    Agrees (graph (p::bs)) (graph bs) (vertexList n bs) := by
  intro x hx y hy
  simp [graph,List.mem_range.mp hx,List.mem_range.mp hy]

theorem graph_right (p : Block n) (bs : List (Block n)) :
    let q := vertexCount n bs
    Agrees (graph (p::bs)) (fun x y => gadgetEdge p.1 (localIndex p.2 q x) (localIndex p.2 q y)) (piece p.2 q) := by
  intro q x hx y hy
  by_cases h : x<q ∧ y<q
  · have tx := piece_old p.2 h.1 hx
    have ty := piece_old p.2 h.2 hy
    have ng := graph_terminals bs (terminal_bound _ tx) (terminal_bound _ ty)
    have ne := gadget_terminals (g := p.1) (terminal_index (q := q) _ tx) (terminal_index (q := q) _ ty)
    simp [graph,← show q = vertexCount n bs from rfl,h,ng,ne]
  · simp [graph,← show q = vertexCount n bs from rfl,h,hx,hy]

theorem graph_cross (p : Block n) (bs : List (Block n)) :
    ∀ x ∈ piece p.2 (vertexCount n bs), x ∉ vertexList n bs →
    ∀ y ∈ vertexList n bs, y ∉ piece p.2 (vertexCount n bs) → ¬ graph (p::bs) x y := by
  intro x _ nx y _ ny
  have h : ¬ x < vertexCount n bs := fun h => nx (List.mem_range.mpr h)
  simp [graph,h,ny]

end DirectedCompletion.Betweenness
