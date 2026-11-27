import LeanProofs.Research.DirectedCompletion.Assembly
import LeanProofs.Research.DirectedCompletion.Lift

namespace DirectedCompletion.Betweenness

def padding (k : Nat) (cs : List (Triple n)) :=
  List.range' (vertexCount n (blocks n cs)) (k - 4)

def reducedOrder (k : Nat) (cs : List (Triple n)) :=
  vertexCount n (blocks n cs) + (k - 4)

def reducedEdge (k : Nat) (cs : List (Triple n)) : Rel Nat :=
  coneList (padding k cs) (graph (blocks n cs))

private instance coneDecidable (D : Rel Nat) [DecidableRel D] :
    (P : List Nat) → DecidableRel (coneList P D)
  | [] => inferInstanceAs (DecidableRel D)
  | z :: P => fun x y => by
    letI := coneDecidable D P x y
    change Decidable (((x = z ∨ y = z) ∧ x ≠ y) ∨ (x ≠ z ∧ y ≠ z ∧ coneList P D x y))
    infer_instance

instance (k : Nat) (cs : List (Triple n)) : DecidableRel (reducedEdge k cs) :=
  coneDecidable (graph (blocks n cs)) (padding k cs)

/-- An explicit square Boolean adjacency matrix in numeric vertex order. -/
def adjacencyMatrix (k : Nat) (cs : List (Triple n)) : List (List Bool) :=
  List.ofFn fun i : Fin (reducedOrder k cs) =>
    List.ofFn fun j : Fin (reducedOrder k cs) => decide (reducedEdge k cs i j)

theorem matrix_size (k : Nat) (cs : List (Triple n)) :
    (adjacencyMatrix k cs).length = reducedOrder k cs ∧
    ∀ row ∈ adjacencyMatrix k cs, row.length = reducedOrder k cs := by
  simp [adjacencyMatrix]

theorem matrix_entry (k : Nat) (cs : List (Triple n)) (i j : Fin (reducedOrder k cs)) :
    ((adjacencyMatrix k cs)[i.val]?.bind (fun row => row[j.val]?)) = some true ↔
      reducedEdge k cs i j := by
  simp [adjacencyMatrix,i.isLt,j.isLt]

theorem order_bound (k : Nat) (cs : List (Triple n)) :
    reducedOrder k cs ≤ n + 4 * (n*(n*n) + cs.length*2) + (k-4) := by
  have sz := count_blocks cs
  unfold reducedOrder vertexCount
  omega

theorem lift_instance (k : Nat) (hk : 4 ≤ k) (cs : List (Triple n)) :
    let bs := blocks n cs
    let U := List.range (reducedOrder k cs)
    (Feasible k (reducedEdge k cs) U ↔ Feasible 4 (graph bs) (vertexList n bs)) ∧
    (Avoid k (reducedEdge k cs) U ↔ Avoid 4 (graph bs) (vertexList n bs)) := by
  let bs := blocks n cs
  let U := vertexList n bs
  let P := padding k cs
  have distinct : P.Nodup := List.nodup_range'
  have fresh : ∀ x ∈ P, x ∉ U := by
    intro x hx hu
    obtain ⟨i,_,eq⟩ := List.mem_range'.mp hx
    have old := List.mem_range.mp hu
    change x < vertexCount n (blocks n cs) at old
    simp at eq
    omega
  have mem (x : Nat) : x ∈ P ++ U ↔ x ∈ List.range (reducedOrder k cs) := by
    simp only [P,U,bs,padding,vertexList,reducedOrder,List.mem_append,List.mem_range',
      Nat.one_mul,List.mem_range]
    constructor
    · rintro (⟨i,hi,e⟩ | h) <;> omega
    · intro h
      by_cases lt : x < vertexCount n (blocks n cs)
      · exact Or.inr lt
      · exact Or.inl ⟨x - vertexCount n (blocks n cs),by omega,by omega⟩
  have transport {A B : List Nat} {D : Rel Nat} (m : ∀ x, x ∈ A ↔ x ∈ B) :
      Avoid k D A → Avoid k D B := fun h W nd sub => h W nd (fun x hx => (m x).mpr (sub hx))
  have feasible {A B : List Nat} {G : Rel Nat} (m : ∀ x, x ∈ A ↔ x ∈ B) :
      Feasible k G A → Feasible k G B := by
    rintro ⟨D,c,safe⟩
    refine ⟨D,⟨fun x hx => c.loopless x ((m x).mpr hx),?_,?_⟩,transport m safe⟩
    · intro x hx y hy
      exact c.total x ((m x).mpr hx) y ((m y).mpr hy)
    · intro x hx y hy
      exact c.both x ((m x).mpr hx) y ((m y).mpr hy)
  have lift := coneList_iff (k := 4) (G := graph bs) P distinct fresh
  have size : 4 + P.length = k := by simp only [P,padding,List.length_range']; omega
  rw [size] at lift
  exact ⟨(Iff.intro (feasible (fun x => (mem x).symm)) (feasible mem)).trans lift.1,
    (Iff.intro (transport (fun x => (mem x).symm)) (transport mem)).trans lift.2⟩

end DirectedCompletion.Betweenness
