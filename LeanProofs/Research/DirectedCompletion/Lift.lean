import LeanProofs.Research.DirectedCompletion.Glue

namespace DirectedCompletion

variable {V : Type} {G D E : Rel V} {k : Nat} {U : List V} {z : V}

def cone (z : V) (D : Rel V) : Rel V := fun x y =>
  ((x = z ∨ y = z) ∧ x ≠ y) ∨ (x ≠ z ∧ y ≠ z ∧ D x y)

def coneList (P : List V) (D : Rel V) : Rel V := P.foldr cone D

theorem cone_simple (simple : Simple G) : Simple (cone z G) := by
  constructor
  · rintro x y (⟨hit, ne⟩ | ⟨hx,hy,e⟩)
    · exact .inl ⟨hit.symm, ne.symm⟩
    · exact .inr ⟨hy,hx,simple.symm e⟩
  · intro x
    simp [cone, simple.loopless]

theorem coneList_simple (P : List V) (simple : Simple G) : Simple (coneList P G) := by
  induction P with
  | nil => exact simple
  | cons z P ih => exact cone_simple ih

private theorem old_cone (fresh : z ∉ U) : Agrees (cone z D) D U := by
  intro x hx y hy
  have nx : x ≠ z := fun e => fresh (e ▸ hx)
  have ny : y ≠ z := fun e => fresh (e ▸ hy)
  simp [cone,nx,ny]

private theorem cone_neighbors (fresh : z ∉ U) (x : V) (hx : x ∈ U) :
    cone z D z x ∧ cone z D x z := by
  have ne : x ≠ z := fun e => fresh (e ▸ hx)
  simp [cone,ne,ne.symm]

private theorem avoid_universal_iff (fresh : z ∉ U) (old : Agrees E D U)
    (neighbors : ∀ x ∈ U, E z x ∧ E x z) :
    Avoid (k+1) E (z :: U) ↔ Avoid k D U := by
  classical
  constructor
  · intro safe W distinct sub strong
    have freshW : z ∉ W := fun t => fresh (sub t)
    apply safe (z :: W) (List.nodup_cons.mpr ⟨freshW, distinct⟩) (List.cons_subset_cons _ sub)
    refine ⟨by simpa using strong.1, ?_⟩
    intro S few p hl hr
    obtain ⟨a,ha⟩ := hl
    obtain ⟨b,hb⟩ := hr
    by_cases del : z ∈ S
    · have ne {s : Bool} {x} (h : Side (z :: W) S p s x) : x ≠ z := fun e => h.2.1 (e ▸ del)
      have down {s : Bool} {x} (h : Side (z :: W) S p s x) : Side W (S.erase z) p s x :=
        ⟨(List.mem_cons.mp h.1).resolve_left (ne h), fun t => h.2.1 (List.mem_of_mem_erase t), h.2.2⟩
      have up {s : Bool} {x} (h : Side W (S.erase z) p s x) : Side (z :: W) S p s x := by
        have nx : x ≠ z := fun eq => freshW (eq ▸ h.1)
        exact ⟨List.mem_cons_of_mem _ h.1, fun t => h.2.1 ((List.mem_erase_of_ne nx).mpr t),h.2.2⟩
      have pos := List.length_pos_of_mem del
      have len := List.length_erase_of_mem del
      obtain ⟨x,y,hx,hy,arc⟩ := strong.2 (S.erase z) (by omega) p ⟨a,down ha⟩ ⟨b,down hb⟩
      exact ⟨x,y,up hx,up hy,(old x (sub hx.1) y (sub hy.1)).mpr arc⟩
    · cases hz : p z with
      | false =>
        have ne : a ≠ z := fun eq => by simpa [eq,hz] using ha.2.2
        exact ⟨a,z,ha,⟨by simp,del,hz⟩,(neighbors a (sub ((List.mem_cons.mp ha.1).resolve_left ne))).2⟩
      | true =>
        have ne : b ≠ z := fun eq => by simpa [eq,hz] using hb.2.2
        exact ⟨z,b,⟨by simp,del,hz⟩,hb,(neighbors b (sub ((List.mem_cons.mp hb.1).resolve_left ne))).1⟩
  · intro safe W distinct sub strong
    let T := W.erase z
    have mem (x : V) : x ∈ T ↔ x ≠ z ∧ x ∈ W := distinct.mem_erase_iff
    have base : T ⊆ U := fun x h => (List.mem_cons.mp (sub ((mem x).mp h).2)).resolve_left ((mem x).mp h).1
    apply safe T (distinct.erase z) base
    have bound := List.le_length_erase (a := z) (l := W)
    have size := strong.1
    refine ⟨by dsimp [T]; omega, ?_⟩
    intro S few p hl hr
    have raiseSide {s : Bool} {x} (h : Side T S p s x) : Side W (z :: S) p s x := by
      obtain ⟨ne,wx⟩ := (mem x).mp h.1
      exact ⟨wx,by simp [ne, h.2.1],h.2.2⟩
    have lowerSide {s : Bool} {x} (h : Side W (z :: S) p s x) : Side T S p s x := by
      have ne : x ≠ z := fun eq => h.2.1 (by simp [eq])
      exact ⟨(mem x).mpr ⟨ne,h.1⟩,fun t => h.2.1 (List.mem_cons_of_mem _ t),h.2.2⟩
    obtain ⟨a, ha⟩ := hl
    obtain ⟨b, hb⟩ := hr
    obtain ⟨x,y,hx,hy,arc⟩ := strong.2 (z :: S) (by simpa using few) p
      ⟨a,raiseSide ha⟩ ⟨b,raiseSide hb⟩
    have lx := lowerSide hx
    have ly := lowerSide hy
    exact ⟨x,y,lx,ly,(old _ (base lx.1) _ (base ly.1)).mp arc⟩

theorem avoid_cone_iff (fresh : z ∉ U) :
    Avoid (k+1) (cone z D) (z :: U) ↔ Avoid k D U :=
  avoid_universal_iff fresh (old_cone fresh) (cone_neighbors fresh)

theorem feasible_cone_iff (fresh : z ∉ U) :
    Feasible (k+1) (cone z G) (z :: U) ↔ Feasible k G U := by
  classical
  constructor
  · rintro ⟨E, comp, safe⟩
    have neigh : ∀ x ∈ U, E z x ∧ E x z := fun x hx =>
      (comp.both _ (by simp) _ (List.mem_cons_of_mem _ hx)).mpr ((cone_neighbors (D := G) fresh x hx).1)
    refine ⟨E,?_,(avoid_universal_iff fresh (fun _ _ _ _ => Iff.rfl) neigh).mp safe⟩
    refine ⟨fun x hx => comp.loopless x (by simp [hx]),?_,?_⟩
    · intro x hx y hy ne
      exact comp.total x (by simp [hx]) y (by simp [hy]) ne
    · intro x hx y hy
      exact (comp.both _ (by simp [hx]) _ (by simp [hy])).trans (old_cone fresh x hx y hy)
  · rintro ⟨D, comp, safe⟩
    refine ⟨cone z D,?_,(avoid_cone_iff fresh).mpr safe⟩
    constructor
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · simp [cone]
      · exact fun e => comp.loopless _ h ((old_cone fresh x h x h).mp e)
    · intro x hx y hy ne
      rcases List.mem_cons.mp hx with rfl | h
      · exact .inl (.inl ⟨.inl rfl,ne⟩)
      rcases List.mem_cons.mp hy with rfl | j
      · exact .inl (.inl ⟨.inr rfl,ne⟩)
      rw [old_cone fresh _ h _ j,old_cone fresh _ j _ h]
      exact comp.total x h y j ne
    · intro x hx y hy
      rcases List.mem_cons.mp hx with rfl | h
      · simp [cone,ne_comm]
      rcases List.mem_cons.mp hy with rfl | j
      · simp [cone,ne_comm]
      rw [old_cone fresh _ h _ j,old_cone fresh _ j _ h,old_cone fresh _ h _ j]
      exact comp.both _ h _ j

theorem coneList_iff (P : List V) (distinct : P.Nodup) (disjoint : ∀ x ∈ P, x ∉ U) :
    (Feasible (k + P.length) (coneList P G) (P ++ U) ↔ Feasible k G U) ∧
    (Avoid (k + P.length) (coneList P G) (P ++ U) ↔ Avoid k G U) := by
  induction P with
  | nil => simp [coneList]
  | cons z P ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
    have outside : z ∉ P ++ U := by simp [fresh,disjoint z (by simp)]
    obtain ⟨f,a⟩ := ih tail (fun x hx => disjoint x (by simp [hx]))
    have len : k + (z :: P).length = (k + P.length) + 1 := by simp [Nat.add_assoc]
    rw [len]
    exact ⟨(feasible_cone_iff outside).trans f,(avoid_cone_iff outside).trans a⟩

end DirectedCompletion
