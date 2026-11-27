import LeanProofs.Research.DirectedCompletion.Certificate

namespace DirectedCompletion

variable {V : Type} {G D : Rel V} {k : Nat} {U : List V}

theorem feasible_implies_avoid (h : Feasible k G U) : Avoid k G U := by
  obtain ⟨D, comp, avoid⟩ := h
  intro W distinct sub strong
  apply avoid W distinct sub
  refine ⟨strong.1, ?_⟩
  intro S few p left right
  obtain ⟨x, y, hx, hy, edge⟩ := strong.2 S few p left right
  exact ⟨x, y, hx, hy, ((comp.both x (sub hx.1) y (sub hy.1)).mpr edge).1⟩

private def orderedArc [DecidableEq V] (G : Rel V) (U : List V) : Rel V :=
  fun x y => G x y ∨ U.idxOf x < U.idxOf y

private instance [DecidableEq V] [DecidableRel G] : DecidableRel (orderedArc G U) :=
  fun x y => inferInstanceAs (Decidable (G x y ∨ U.idxOf x < U.idxOf y))

private theorem ordered_spec [DecidableEq V] (simple : Simple G) (small : U.length ≤ k) :
    Completion G (orderedArc G U) U ∧ Avoid k (orderedArc G U) U := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x _ e
    exact e.elim (simple.loopless x) (Nat.lt_irrefl _)
  · intro x hx y hy ne
    have diff : U.idxOf x ≠ U.idxOf y := by
      intro eq
      have ax := List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)
      have ay := List.getElem_idxOf (List.idxOf_lt_length_of_mem hy)
      apply ne
      exact ax.symm.trans ((getElem_congr_idx eq).trans ay)
    rcases Nat.lt_or_gt_of_ne diff with lt | gt
    · exact .inl (.inr lt)
    · exact .inr (.inr gt)
  · intro x _ y _
    constructor
    · rintro ⟨(h | lt), (h' | gt)⟩
      · exact h
      · exact h
      · exact simple.symm h'
      · omega
    · intro h
      exact ⟨.inl h, .inl (simple.symm h)⟩
  · intro W dw sub h
    have := dw.length_le_of_subset sub
    have := h.1
    omega

private def converse (D : Rel V) : Rel V := fun x y => D y x

private theorem converse_completion (h : Completion G D U) : Completion G (converse D) U := by
  refine ⟨h.loopless, ?_, ?_⟩
  · intro x hx y hy ne
    exact (h.total x hx y hy ne).symm
  · intro x hx y hy
    exact and_comm.trans (h.both x hx y hy)

private theorem converse_avoid (h : Avoid k D U) : Avoid k (converse D) U := by
  intro W dw sub strong
  apply h W dw sub
  refine ⟨strong.1, ?_⟩
  intro S few p left right
  let q := fun x => !p x
  have hl (x : V) : Side W S q false x ↔ Side W S p true x := by simp [Side, q]
  have hr (x : V) : Side W S q true x ↔ Side W S p false x := by simp [Side, q]
  obtain ⟨x, hx⟩ := left
  obtain ⟨y, hy⟩ := right
  obtain ⟨b, a, hb, ha, e⟩ := strong.2 S few q ⟨y, (hr _).mpr hy⟩ ⟨x, (hl _).mpr hx⟩
  exact ⟨a, b, (hl _).mp ha, (hr _).mp hb, e⟩

private theorem reverse_agrees {L R S : List V} {DL DR : Rel V}
    (cl : Completion G DL L) (cr : Completion G DR R)
    (overlap : ∀ z ∈ L, z ∈ R → z ∈ S) (small : S.length ≤ 2)
    (agree : ¬ ∀ x ∈ L, x ∈ R → ∀ y ∈ L, y ∈ R → (DL x y ↔ DR x y)) :
    ∀ x ∈ L, x ∈ R → ∀ y ∈ L, y ∈ R → (DL x y ↔ DR y x) := by
  classical
  simp only [Classical.not_forall] at agree
  obtain ⟨a, ha, ar, b, hb, br, mismatch⟩ := agree
  have ne : a ≠ b := by
    rintro rfl
    exact mismatch (iff_of_false (cl.loopless a ha) (cr.loopless a ar))
  have pair (x : V) (xl : x ∈ L) (xr : x ∈ R) : x = a ∨ x = b := by
    apply Classical.byContradiction
    intro absent
    have xa : x ≠ a := fun e => absent (.inl e)
    have xb : x ≠ b := fun e => absent (.inr e)
    have dist : [x, a, b].Nodup := by simp [xa, xb, ne]
    have sub : [x, a, b] ⊆ S := by
      intro z hz
      simp at hz
      rcases hz with rfl | rfl | rfl
      · exact overlap _ xl xr
      · exact overlap _ ha ar
      · exact overlap _ hb br
    have le := dist.length_le_of_subset sub
    simp at le
    omega
  have tl := cl.total a ha b hb ne
  have tr := cr.total a ar b br ne
  have bl := cl.both a ha b hb
  have bR := cr.both a ar b br
  have ab : DL a b ↔ DR b a := by grind
  have ba : DL b a ↔ DR a b := by grind
  intro x xl xr y yl yr
  rcases pair x xl xr with rfl | rfl <;> rcases pair y yl yr with rfl | rfl
  · exact iff_of_false (cl.loopless _ xl) (cr.loopless _ xr)
  · exact ab
  · exact ba
  · exact iff_of_false (cl.loopless _ xl) (cr.loopless _ xr)

/-- Two pieces can choose consistent completions if their overlap has at most two vertices. -/
theorem align_on_two {L R S : List V} {DL DR : Rel V}
    (cl : Completion G DL L) (cr : Completion G DR R) (avoid : Avoid k DR R)
    (overlap : ∀ z ∈ L, z ∈ R → z ∈ S) (small : S.length ≤ 2) :
    ∃ E, Completion G E R ∧ Avoid k E R ∧
      ∀ x ∈ L, x ∈ R → ∀ y ∈ L, y ∈ R → (DL x y ↔ E x y) := by
  classical
  by_cases agree : ∀ x ∈ L, x ∈ R → ∀ y ∈ L, y ∈ R → (DL x y ↔ DR x y)
  · exact ⟨DR,cr,avoid,agree⟩
  · exact ⟨converse DR,converse_completion cr,converse_avoid avoid,
      reverse_agrees cl cr overlap small agree⟩

abbrev BoolArc (f : V → V → Bool) : Rel V := fun x y => f x y = true

private theorem rel_decide (E : Rel V) [DecidableRel E] :
    BoolArc (fun x y => decide (E x y)) = E := by
  funext x y
  exact propext decide_eq_true_iff

private def overlapMatches [DecidableEq V] (L R : List V) (l r : V → V → Bool) : Bool :=
  decide (∀ x ∈ L, x ∈ R → ∀ y ∈ L, y ∈ R → (BoolArc l x y ↔ BoolArc r x y))

/-- Store the reversal decision once per split, so an arc lookup visits just
one child and never rechecks agreement on its separators. -/
private inductive OrientedCutTree (V : Type) where
  | leaf
  | split (L R : List V) (keep : Bool) (l r : OrientedCutTree V)

private def OrientedCutTree.arc [DecidableEq V] (G : Rel V) [DecidableRel G] (U : List V) :
    OrientedCutTree V → V → V → Bool
  | .leaf => fun x y => decide (orderedArc G U x y)
  | .split L R keep t u =>
    let left := t.arc G L
    let right := u.arc G R
    let aligned := if keep then right else fun x y => right y x
    fun x y => decide (glueArc L R (BoolArc left) (BoolArc aligned) x y)

private def CutTree.prepare [DecidableEq V] (G : Rel V) [DecidableRel G] :
    CutTree V → OrientedCutTree V
  | .leaf => .leaf
  | .split L R t u =>
    let left := t.prepare G
    let right := u.prepare G
    .split L R (overlapMatches L R (left.arc G L) (right.arc G R)) left right

def CutTree.orient [DecidableEq V] (G : Rel V) [DecidableRel G] (U : List V)
    (t : CutTree V) : V → V → Bool := (t.prepare G).arc G U

theorem CutTree.orient_spec [DecidableEq V] [DecidableRel G] (simple : Simple G)
    (hk : k ≤ 3) (t : CutTree V) (h : t.Valid k G U) :
    Completion G (BoolArc (t.orient G U)) U ∧ Avoid k (BoolArc (t.orient G U)) U := by
  induction t generalizing U with
  | leaf =>
    simp only [CutTree.orient,CutTree.prepare,OrientedCutTree.arc,rel_decide]
    exact ordered_spec simple h
  | split L R t u ih jh =>
    obtain ⟨cut,hl,hr⟩ := h
    let S := L.filter fun x => decide (x ∈ R)
    have overlap : ∀ z ∈ L, z ∈ R → z ∈ S := fun z zl zr =>
      List.mem_filter.mpr ⟨zl,decide_eq_true zr⟩
    let l := t.orient G L
    let r := u.orient G R
    obtain ⟨cl,al⟩ := ih hl
    obtain ⟨cr,ar⟩ := jh hr
    let chosen := if overlapMatches L R l r then r else fun x y => r y x
    have aligned : Completion G (BoolArc chosen) R ∧ Avoid k (BoolArc chosen) R ∧
        ∀ x ∈ L, x ∈ R → ∀ y ∈ L, y ∈ R → (BoolArc l x y ↔ BoolArc chosen x y) := by
      dsimp only [chosen,overlapMatches]
      simp only [decide_eq_true_eq]
      split
      next ok => exact ⟨cr,ar,ok⟩
      next mismatch =>
        have few : S.length < k := cut.smallOverlap
        exact ⟨converse_completion cr,converse_avoid ar,
          reverse_agrees cl cr overlap (by omega) mismatch⟩
    obtain ⟨cc,ac,same⟩ := aligned
    have hGlue := glue_spec simple cut.cover cut.subLeft.subset cut.subRight.subset
      overlap cut.smallOverlap cut.oneWay cl al cc ac same
    simp only [CutTree.orient,CutTree.prepare,OrientedCutTree.arc,rel_decide]
    exact ⟨hGlue.1,hGlue.2.1⟩

theorem recursive_completion_iff (simple : Simple G) (hk : k ≤ 3) (distinct : U.Nodup) :
    Feasible k G U ↔ Avoid k G U := by
  classical
  refine ⟨feasible_implies_avoid, fun h => ?_⟩
  obtain ⟨t,valid,_⟩ := (CutTree.avoidance_certificate_iff G U distinct).mp h
  exact ⟨BoolArc (t.orient G U), t.orient_spec simple hk valid⟩

end DirectedCompletion
