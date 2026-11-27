import LeanProofs.Research.DirectedCompletion.Certificate

namespace DirectedCompletion.CutTree

variable {V : Type} [DecidableEq V]

private def deletions (U : List V) : Nat → List (List V)
  | 0 => [[]]
  | r+1 =>
    let smaller := deletions U r
    [] :: U.flatMap (fun x => smaller.map (x :: ·))

omit [DecidableEq V] in
private theorem deletions_mem {U S : List V} (sub : S ⊆ U) (small : S.length ≤ r) :
    S ∈ deletions U r := by
  induction r generalizing S with
  | zero =>
    have e := List.length_eq_zero_iff.mp (by omega : S.length = 0)
    simp [deletions,e]
  | succ r ih =>
    cases S with
    | nil => simp [deletions]
    | cons x xs =>
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      refine ⟨x,sub (.head ..),List.mem_map.mpr ⟨xs,ih (fun _ h => sub (.tail _ h)) ?_,rfl⟩⟩
      simp at small
      omega

private def grow (D : Rel V) [DecidableRel D] (U : List V) (seen : List V) : Nat → List V
  | 0 => seen
  | fuel+1 =>
    match U.find? (fun y => decide (y ∉ seen ∧ ∃ x ∈ seen, D x y)) with
    | none => seen
    | some y => grow D U (y::seen) fuel

private theorem grow_spec {D : Rel V} [DecidableRel D] {U seen : List V} {P : V → Prop}
    (base : seen ⊆ U) (nd : seen.Nodup) (enough : U.length ≤ seen.length + fuel)
    (invariant : ∀ x ∈ seen, P x) (step : ∀ x, P x → ∀ y ∈ U, D x y → P y) :
    let C := grow D U seen fuel
    seen ⊆ C ∧ (∀ x ∈ C, P x) ∧ (∀ x ∈ C, ∀ y ∈ U, D x y → y ∈ C) := by
  induction fuel generalizing seen with
  | zero =>
    refine ⟨List.Subset.refl _,invariant,?_⟩
    intro _ _ y hy _
    apply Classical.byContradiction
    intro no
    have too := (List.nodup_cons.mpr ⟨no,nd⟩).length_le_of_subset (l₂ := U)
      (List.cons_subset.mpr ⟨hy,base⟩)
    simp [grow] at *
    omega
  | succ fuel ih =>
    simp only [grow]
    split
    next eq =>
      refine ⟨List.Subset.refl _,invariant,?_⟩
      intro x hx y hy e
      exact Classical.byContradiction (fun no => List.find?_eq_none.mp eq y hy
        (decide_eq_true ⟨no,x,hx,e⟩))
    next y eq =>
      have hy := List.mem_of_find?_eq_some eq
      have found : y ∉ seen ∧ ∃ x ∈ seen, D x y := by simpa using List.find?_some eq
      obtain ⟨fresh,x,hx,e⟩ := found
      have smaller : U.length ≤ (y::seen).length + fuel := by simp; omega
      have all : ∀ z ∈ y :: seen, P z := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | h
        · exact step x (invariant x hx) _ hy e
        · exact invariant z h
      have h := ih (List.cons_subset.mpr ⟨hy,base⟩) (List.nodup_cons.mpr ⟨fresh,nd⟩) smaller all
      exact ⟨fun _ hm => h.1 (.tail _ hm),h.2⟩

private def candidate (D : Rel V) [DecidableRel D] (U S : List V) (x : V) : List V × List V :=
  let live := U.filter (fun z => decide (z ∉ S))
  let C := grow D live [x] live.length
  (U.filter (fun z => decide (z ∈ S ∨ z ∉ C)), U.filter (fun z => decide (z ∈ S ∨ z ∈ C)))

/-- Try each deletion list of length at most k-1 and each surviving start vertex. -/
def findSplit (k : Nat) (D : Rel V) [DecidableRel D] (U : List V) : Option (List V × List V) :=
  (deletions U (k-1)).findSome? fun S =>
    (U.filter (fun x => decide (x ∉ S))).findSome? fun x =>
      let pair := candidate D U S x
      if SplitAt k D U pair.1 pair.2 then some pair else none

theorem findSplit_sound {k : Nat} {D : Rel V} [DecidableRel D] {U L R : List V}
    (found : findSplit k D U = some (L,R)) : SplitAt k D U L R := by
  obtain ⟨_,_,h⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨_,_,h⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at h
  split at h
  next cond =>
    cases h
    exact cond
  next => contradiction

private theorem candidate_cuts {D : Rel V} [DecidableRel D] {U S : List V} {x y : V}
    (nd : U.Nodup) (large : k < U.length) (few : S.length < k) (P : V → Prop)
    (hx : x ∈ U) (hsx : x ∉ S) (px : P x)
    (hy : y ∈ U) (hsy : y ∉ S) (py : ¬ P y)
    (closed : ∀ a, P a → ∀ b ∈ U, b ∉ S → D a b → P b) :
    let pair := candidate D U S x
    SplitAt k D U pair.1 pair.2 := by
  let live := U.filter (fun z => decide (z ∉ S))
  let C := grow D live [x] live.length
  have seen := grow_spec (D := D) (P := P) (U := live) (seen := [x]) (fuel := live.length)
    (by intro z hz; obtain rfl := List.mem_singleton.mp hz; exact List.mem_filter.mpr ⟨hx,decide_eq_true hsx⟩)
    (by simp) (by simp <;> omega) (by simpa using px) (fun a pa b hb => closed a pa b
      (List.mem_filter.mp hb).1 (of_decide_eq_true (List.mem_filter.mp hb).2))
  have cx : x ∈ C := seen.1 (by simp)
  have cy : y ∉ C := fun c => py (seen.2.1 y c)
  change SplitAt k D U (U.filter (fun z => decide (z ∈ S ∨ z ∉ C)))
    (U.filter (fun z => decide (z ∈ S ∨ z ∈ C)))
  constructor
  · exact List.filter_sublist
  · exact List.filter_sublist
  · intro z hz
    simp [hz]
    grind
  · exact List.length_filter_lt_length_iff_exists.mpr ⟨x,hx,by simp [hsx,cx]⟩
  · exact List.length_filter_lt_length_iff_exists.mpr ⟨y,hy,by simp [hsy,cy]⟩
  · apply Nat.lt_of_le_of_lt _ few
    apply List.Nodup.length_le_of_subset ((nd.filter _).filter _)
    intro z hz
    simp at hz
    grind
  · intro a ar al b bl br ab
    simp at ar al bl br
    have ac : a ∈ C := by grind
    have bc : b ∉ C := by grind
    apply bc
    exact seen.2.2 a ac b (List.mem_filter.mpr ⟨bl.1, decide_eq_true (by grind)⟩) ab
  · exact large

theorem strong_of_findSplit_none {D : Rel V} [DecidableRel D] {U : List V}
    (nd : U.Nodup) (large : k < U.length) (fail : findSplit k D U = none) : Strong k D U := by
  refine ⟨large,?_⟩
  intro S few p left right
  obtain ⟨x,hx,sx,px⟩ := left
  obtain ⟨y,hy,sy,py⟩ := right
  apply Classical.byContradiction
  intro none
  let T := S.filter (fun z => decide (z ∈ U))
  have subset : T ⊆ U := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have small : T.length < k := Nat.lt_of_le_of_lt (List.length_filter_le ..) few
  have mem (z) (hz : z ∈ U) : z ∈ T ↔ z ∈ S := by simp [T,hz]
  have tx := fun h => sx ((mem _ hx).mp h)
  have ty := fun h => sy ((mem _ hy).mp h)
  have cuts := candidate_cuts (D := D) nd large small (fun z => z ∈ U ∧ z ∉ S ∧ p z = true)
    hx tx ⟨hx,sx,px⟩ hy ty (by simp [py]) (by
      intro a ha b hb sb arc
      have bs := fun h => sb ((mem _ hb).mpr h)
      refine ⟨hb,bs,?_⟩
      cases tag : p b with
      | true => rfl
      | false => exact False.elim (none ⟨a,b,ha,⟨hb,bs,tag⟩,arc⟩))
  have t := List.findSome?_eq_none_iff.mp fail T (deletions_mem subset (by omega))
  have f := List.findSome?_eq_none_iff.mp t x (List.mem_filter.mpr ⟨hx,decide_eq_true tx⟩)
  simp [cuts] at f

theorem SplitAt.not_strong {D : Rel V} {U L R : List V} (h : SplitAt k D U L R)
    (nd : U.Nodup) : ¬ Strong k D U := by
  intro strong
  have miss {T : List V} (small : T.length < U.length) : ∃ x ∈ U, x ∉ T := by
    apply Classical.byContradiction
    intro no
    have sub : U ⊆ T := fun z hz => Classical.byContradiction (fun m => no ⟨z,hz,m⟩)
    exact Nat.not_le_of_lt small (nd.length_le_of_subset sub)
  obtain ⟨x,hx,xl⟩ := miss h.leftSmaller
  obtain ⟨y,hy,yr⟩ := miss h.rightSmaller
  have yl := (List.mem_append.mp (h.cover hy)).resolve_right yr
  let S := L.filter fun z => decide (z ∈ R)
  have mem (z) : z ∈ S ↔ z ∈ L ∧ z ∈ R := by simp [S]
  let p := fun z => decide (z ∉ L)
  obtain ⟨a,b,ha,hb,e⟩ := strong.2 S h.smallOverlap p
    ⟨x,hx,fun hs => xl ((mem _).mp hs).1,by simp [p,xl]⟩
    ⟨y,hy,fun hs => yr ((mem _).mp hs).2,by simp [p,yl]⟩
  have al : a ∉ L := of_decide_eq_true ha.2.2
  have bl : b ∈ L := by simpa [p] using hb.2.2
  exact h.oneWay _ ((List.mem_append.mp (h.cover ha.1)).resolve_left al) al _ bl
    (fun br => hb.2.1 ((mem b).mpr ⟨bl,br⟩)) e

theorem findSplit_none_iff {D : Rel V} [DecidableRel D] {U : List V}
    (nd : U.Nodup) (large : k < U.length) : findSplit k D U = none ↔ Strong k D U := by
  refine ⟨strong_of_findSplit_none nd large, ?_⟩
  intro strong
  cases h : findSplit k D U with
  | none => rfl
  | some pair => exact False.elim ((findSplit_sound h).not_strong nd strong)

end DirectedCompletion.CutTree
