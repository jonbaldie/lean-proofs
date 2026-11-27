import LeanProofs.Research.DirectedCompletion.Recursive

namespace DirectedCompletion

def addArc (D : Rel V) (a b : V) : Rel V :=
  fun x y => D x y ∨ (x = a ∧ y = b)

def addEdge (G : Rel V) (a b : V) : Rel V :=
  addArc (addArc G a b) b a

def EdgeMaximal (k : Nat) (G : Rel V) (U : List V) : Prop :=
  Avoid k G U ∧ ∀ a ∈ U, ∀ b ∈ U, a ≠ b → ¬ G a b → ¬ Avoid k (addEdge G a b) U

def Saturated (k : Nat) (D : Rel V) (U : List V) : Prop :=
  Avoid k D U ∧ ∀ a ∈ U, ∀ b ∈ U, a ≠ b → ¬ D a b → ¬ Avoid k (addArc D a b) U

/-- Count the two possible arcs of each unordered pair separately. The list
gives each unordered pair one position when it has no duplicate vertices. -/
noncomputable def arcCount (D : Rel V) : List V → Nat
  | [] => 0
  | x :: xs => by classical
                  exact (xs.filter (fun y => decide (D x y))).length +
                    (xs.filter (fun y => decide (D y x))).length + arcCount D xs

noncomputable def edgeCount (G : Rel V) : List V → Nat
  | [] => 0
  | x :: xs => by classical
                  exact (xs.filter (fun y => decide (G x y))).length + edgeCount G xs

private theorem pairs_succ (n : Nat) :
    (n+1)*n/2 = n + n*(n-1)/2 := by
  cases n with
  | zero => decide
  | succ m =>
    simp only [Nat.add_one_sub_one]
    have step : (m+1+1)*(m+1) = (m+1)*m + 2*(m+1) := by
      simp [Nat.add_mul, Nat.mul_add, Nat.mul_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    omega

private theorem pairCounts {G D : Rel V} {U : List V} (c : Completion G D U)
    {x : V} (hx : x ∈ U) {xs : List V} (sub : xs ⊆ U) (fresh : x ∉ xs) :
    (xs.filter (fun y => @decide (D x y) (Classical.propDecidable _))).length +
    (xs.filter (fun y => @decide (D y x) (Classical.propDecidable _))).length =
    xs.length + (xs.filter (fun y => @decide (G x y) (Classical.propDecidable _))).length := by
  classical
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have hy : y ∈ U := sub (by simp)
    have rest := ih (fun _ h => sub (.tail _ h)) (fun h => fresh (.tail _ h))
    have ne : x ≠ y := fun eq => fresh (by simp [eq])
    have tot := c.total _ hx _ hy ne
    have both := c.both _ hx _ hy
    by_cases xy : D x y <;> by_cases yx : D y x <;> simp_all <;> omega

theorem arcCount_completion {G D : Rel V} {U : List V} (c : Completion G D U) (nd : U.Nodup) :
    arcCount D U = U.length * (U.length - 1) / 2 + edgeCount G U := by
  classical
  induction U with
  | nil => simp [arcCount,edgeCount]
  | cons x xs ih =>
    have hnd := List.nodup_cons.mp nd
    have tail : Completion G D xs :=
      ⟨fun y hy => c.loopless _ (.tail _ hy),
       fun y hy z hz => c.total y (.tail _ hy) z (.tail _ hz),
       fun y hy z hz => c.both y (.tail _ hy) z (.tail _ hz)⟩
    have sum := pairCounts c (List.Mem.head _) (fun _ h => List.Mem.tail x h) hnd.1
    rw [arcCount, sum, ih tail hnd.2, edgeCount, List.length_cons]
    rw [Nat.add_one_sub_one, pairs_succ]
    omega

def bidirected (D : Rel V) : Rel V := fun x y => x ≠ y ∧ D x y ∧ D y x

private theorem bidirected_simple (D : Rel V) : Simple (bidirected D) :=
  ⟨fun h => ⟨h.1.symm,h.2.2,h.2.1⟩, fun _ h => h.1 rfl⟩

private theorem row_upper (D : Rel V) (x : V) (xs : List V) (fresh : x ∉ xs) :
    (xs.filter (fun y => @decide (D x y) (Classical.propDecidable _))).length +
    (xs.filter (fun y => @decide (D y x) (Classical.propDecidable _))).length ≤
    xs.length + (xs.filter (fun y => @decide (bidirected D x y) (Classical.propDecidable _))).length := by
  classical
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have ne : x ≠ y := fun e => fresh (by simp [e])
    have rest := ih (fun h => fresh (.tail _ h))
    have same : bidirected D x y ↔ D x y ∧ D y x := by simp [bidirected,ne]
    by_cases xy : D x y <;> by_cases yx : D y x <;> simp [same,xy,yx] <;> omega

theorem arcCount_upper (D : Rel V) {U : List V} (nd : U.Nodup) :
    arcCount D U ≤ U.length*(U.length-1)/2 + edgeCount (bidirected D) U := by
  induction U with
  | nil => simp [arcCount,edgeCount]
  | cons x xs ih =>
    have ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have lower := ih tail
    have row := row_upper D x xs fresh
    rw [arcCount,edgeCount,List.length_cons,Nat.add_one_sub_one,pairs_succ]
    omega

/-- A uniform upper bound on undirected edges is equivalent to the shifted
bound on directed arcs for every fixed finite vertex set. -/
theorem extremal_transfer {V : Type} {U : List V} (nd : U.Nodup) (hk : k ≤ 3) (m : Nat) :
    (∀ G : Rel V, Simple G → Avoid k G U → edgeCount G U ≤ m) ↔
    (∀ D : Rel V, Avoid k D U → arcCount D U ≤ U.length*(U.length-1)/2 + m) := by
  constructor
  · intro bound D safe
    have avoids : Avoid k (bidirected D) U := by
      intro W dist sub strong
      apply safe W dist sub
      refine ⟨strong.1,?_⟩
      intro S few p l r
      obtain ⟨x,y,hx,hy,arc⟩ := strong.2 S few p l r
      exact ⟨x,y,hx,hy,arc.2.1⟩
    exact Nat.le_trans (arcCount_upper D nd)
      (Nat.add_le_add_left (bound _ (bidirected_simple D) avoids) _)
  · intro bound G simple safe
    obtain ⟨D,c,a⟩ := (recursive_completion_iff simple hk nd).mpr safe
    have total := bound D a
    rw [arcCount_completion c nd] at total
    omega

theorem saturation_transfer {G : Rel V} {U : List V} (simple : Simple G) (nd : U.Nodup)
    (hk : k ≤ 3) (maximal : EdgeMaximal k G U) :
    ∃ D, Completion G D U ∧ Saturated k D U ∧
      arcCount D U = U.length * (U.length - 1) / 2 + edgeCount G U := by
  obtain ⟨D,c,safe⟩ := (recursive_completion_iff simple hk nd).mpr maximal.1
  refine ⟨D,c,⟨safe,?_⟩,arcCount_completion c nd⟩
  intro a ha b hb ne miss avoids
  have ng : ¬ G a b := fun e => miss ((c.both _ ha _ hb).mpr e).1
  have rev := (c.total _ ha _ hb ne).resolve_left miss
  apply maximal.2 a ha b hb ne ng
  intro W dist sub strong
  apply avoids W dist sub
  refine ⟨strong.1,?_⟩
  intro S few p l r
  obtain ⟨x,y,lx,ry,e⟩ := strong.2 S few p l r
  refine ⟨x,y,lx,ry,?_⟩
  rcases e with ((xy | ⟨rfl,rfl⟩) | ⟨rfl,rfl⟩)
  · exact .inl ((c.both _ (sub lx.1) _ (sub ry.1)).mpr xy).1
  · exact .inr ⟨rfl,rfl⟩
  · exact .inl rev

end DirectedCompletion
