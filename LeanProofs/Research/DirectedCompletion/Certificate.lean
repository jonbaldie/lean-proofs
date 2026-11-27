import LeanProofs.Research.DirectedCompletion.Glue

namespace DirectedCompletion

inductive CutTree (V : Type) where
  | leaf
  | split (left right : List V) (leftTree rightTree : CutTree V)

namespace CutTree

def nodes : CutTree V → Nat
  | .leaf => 1
  | .split _ _ t u => t.nodes + u.nodes + 1

structure SplitAt [DecidableEq V] (k : Nat) (D : Rel V) (U L R : List V) : Prop where
  subLeft : L.Sublist U
  subRight : R.Sublist U
  cover : U ⊆ L ++ R
  leftSmaller : L.length < U.length
  rightSmaller : R.length < U.length
  smallOverlap : (L.filter fun x => decide (x ∈ R)).length < k
  oneWay : ∀ x ∈ R, x ∉ L → ∀ y ∈ L, y ∉ R → ¬ D x y
  large : k < U.length

instance [DecidableEq V] {k : Nat} {D : Rel V} [DecidableRel D] {U L R : List V} :
    Decidable (SplitAt k D U L R) :=
  decidable_of_iff (L.Sublist U ∧ R.Sublist U ∧ U ⊆ L ++ R ∧ L.length < U.length ∧
    R.length < U.length ∧ (L.filter fun x => decide (x ∈ R)).length < k ∧
    (∀ x ∈ R, x ∉ L → ∀ y ∈ L, y ∉ R → ¬ D x y) ∧ k < U.length)
    ⟨fun ⟨a,b,c,d,e,f,g,h⟩ => ⟨a,b,c,d,e,f,g,h⟩,
     fun h => ⟨h.subLeft,h.subRight,h.cover,h.leftSmaller,h.rightSmaller,h.smallOverlap,h.oneWay,h.large⟩⟩

def Valid [DecidableEq V] (k : Nat) (D : Rel V) (U : List V) : CutTree V → Prop
  | .leaf => U.length ≤ k
  | .split L R t u => SplitAt k D U L R ∧ t.Valid k D L ∧ u.Valid k D R

instance validDecidable [DecidableEq V] {k : Nat} {D : Rel V} [DecidableRel D]
    (U : List V) (t : CutTree V) : Decidable (t.Valid k D U) :=
  match t with
  | .leaf => inferInstanceAs (Decidable (U.length ≤ k))
  | .split L R t u => by
    letI := validDecidable (k := k) (D := D) L t
    letI := validDecidable (k := k) (D := D) R u
    dsimp only [Valid]
    infer_instance

theorem sound [DecidableEq V] {D : Rel V} {U : List V} {t : CutTree V}
    (h : t.Valid k D U) : Avoid k D U := by
  induction t generalizing U with
  | leaf =>
    intro W nd sub hW
    have le := nd.length_le_of_subset sub
    have len := hW.1
    change U.length ≤ k at h
    omega
  | split L R t u ih jh =>
    obtain ⟨cut,lt,rt⟩ := h
    exact avoid_glue cut.cover (fun _ hl hr => List.mem_filter.mpr ⟨hl,decide_eq_true hr⟩)
      cut.smallOverlap (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      cut.oneWay (ih lt) (jh rt)

theorem split_budget [DecidableEq V] {D : Rel V} {U L R : List V}
    (cut : SplitAt k D U L R) (nd : U.Nodup) :
    (2*(L.length-k)+1) + (2*(R.length-k)+1) + 1 ≤ 2*(U.length-k)+1 := by
  let exclusive := L.filter (fun z => decide (z ∉ R))
  have distinct : (exclusive ++ R).Nodup := by
    refine List.nodup_append.mpr
      ⟨(cut.subLeft.nodup nd).filter _,cut.subRight.nodup nd,?_⟩
    rintro x hx y hy rfl
    exact (of_decide_eq_true (List.mem_filter.mp hx).2) hy
  have inside : exclusive ++ R ⊆ U := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact cut.subLeft.subset (List.mem_filter.mp h).1
    · exact cut.subRight.subset h
  have count := distinct.length_le_of_subset inside
  rw [List.length_append] at count
  have partition (T : List V) : (T.filter (fun z => decide (z ∉ R))).length +
      (T.filter (fun z => decide (z ∈ R))).length = T.length := by
    induction T with
    | nil => simp
    | cons x xs ih => by_cases h : x ∈ R <;> simp [h] at ih ⊢ <;> omega
  have sum := partition L
  change exclusive.length + _ = _ at sum
  have := cut.leftSmaller
  have := cut.rightSmaller
  have := cut.smallOverlap
  have := cut.large
  omega

theorem nodes_le [DecidableEq V] {D : Rel V} {U : List V} {t : CutTree V}
    (h : t.Valid k D U) (nd : U.Nodup) : t.nodes ≤ 2*(U.length-k)+1 := by
  induction t generalizing U with
  | leaf => simp [nodes]
  | split L R t u ih jh =>
    obtain ⟨cut,lt,rt⟩ := h
    have := ih lt (cut.subLeft.nodup nd)
    have := jh rt (cut.subRight.nodup nd)
    have := split_budget cut nd
    dsimp [nodes]; omega

private theorem build [DecidableEq V] {D : Rel V} {U : List V} (nd : U.Nodup)
    (avoid : Avoid k D U) : ∃ t : CutTree V, t.Valid k D U := by
  classical
  by_cases small : U.length ≤ k
  · exact ⟨.leaf,small⟩
  have cut : ∃ S : List V, S.length < k ∧ ∃ p : V → Bool,
      (∃ x, Side U S p true x) ∧ (∃ y, Side U S p false y) ∧
      ¬ ∃ x y, Side U S p true x ∧ Side U S p false y ∧ D x y := by
    apply Classical.byContradiction
    intro none
    apply avoid U nd (fun _ h => h)
    refine ⟨by omega,?_⟩
    intro S few p l r
    exact Classical.byContradiction (fun h => none ⟨S,few,p,l,r,h⟩)
  obtain ⟨S,few,p,⟨x,hx⟩,⟨y,hy⟩,blocked⟩ := cut
  let tag (b : Bool) (z : V) := decide (z ∈ S ∨ p z = b)
  let P (b : Bool) := U.filter (tag b)
  have mem (z : V) (b : Bool) : z ∈ P b ↔ z ∈ U ∧ (z ∈ S ∨ p z = b) := by simp [P,tag]
  have overlap {z} (l : z ∈ P false) (r : z ∈ P true) : z ∈ S := by
    have := ((mem _ _).mp l).2
    have := ((mem _ _).mp r).2
    grind
  have sub (b : Bool) : (P b).Sublist U := List.filter_sublist
  have strict (b : Bool) (z : V) (hz : Side U S p (!b) z) : (P b).length < U.length := by
    apply List.length_filter_lt_length_iff_exists.mpr
    exact ⟨z,hz.1,by simp [tag,hz.2.1,hz.2.2]⟩
  have sl := strict false x hx
  have sr := strict true y hy
  have split : SplitAt k D U (P false) (P true) := by
    constructor
    · exact sub false
    · exact sub true
    · intro z hz
      cases h : p z <;> simp [mem,h,hz]
    · exact sl
    · exact sr
    · apply Nat.lt_of_le_of_lt _ few
      apply List.Nodup.length_le_of_subset ((nd.filter (tag false)).filter _)
      intro z hz
      obtain ⟨l,r⟩ := List.mem_filter.mp hz
      exact overlap l (of_decide_eq_true r)
    · intro a ar al b bl br e
      obtain ⟨au,fa⟩ := (mem _ _).mp ar
      obtain ⟨bu,fb⟩ := (mem _ _).mp bl
      have az : a ∉ S := fun h => al ((mem _ _).mpr ⟨au,.inl h⟩)
      have bz : b ∉ S := fun h => br ((mem _ _).mpr ⟨bu,.inl h⟩)
      exact blocked ⟨a,b,⟨au,az,fa.resolve_left az⟩,⟨bu,bz,fb.resolve_left bz⟩,e⟩
    · exact Nat.lt_of_not_ge small
  have child (b : Bool) : Avoid k D (P b) := fun W h hs => avoid W h (hs.trans (sub b).subset)
  obtain ⟨l,hl⟩ := build (nd.filter (tag false)) (child false)
  obtain ⟨r,hr⟩ := build (nd.filter (tag true)) (child true)
  exact ⟨.split (P false) (P true) l r,split,hl,hr⟩
termination_by U.length

theorem avoidance_certificate_iff [DecidableEq V] (D : Rel V) (U : List V) (nd : U.Nodup) :
    Avoid k D U ↔ ∃ t : CutTree V, t.Valid k D U ∧ t.nodes ≤ 2*(U.length-k)+1 :=
  ⟨fun safe => (build nd safe).elim (fun t h => ⟨t,h,nodes_le h nd⟩),
   fun ⟨_,h,_⟩ => sound h⟩

end CutTree
end DirectedCompletion
