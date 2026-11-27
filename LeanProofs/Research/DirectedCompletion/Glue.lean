import LeanProofs.Research.DirectedCompletion.Basic

namespace DirectedCompletion

def Agrees (D E : Rel V) (U : List V) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, D x y ↔ E x y

theorem avoid_glue {k : Nat} {D DL DR : Rel V} {U L R S : List V}
    (cover : U ⊆ L ++ R) (overlap : ∀ x ∈ L, x ∈ R → x ∈ S) (few : S.length < k)
    (left : Agrees D DL L) (right : Agrees D DR R)
    (cross : ∀ x ∈ R, x ∉ L → ∀ y ∈ L, y ∉ R → ¬ D x y)
    (aL : Avoid k DL L) (aR : Avoid k DR R) : Avoid k D U := by
  classical
  intro W nd sub h
  have inside {T : List V} {E : Rel V} (eqv : Agrees D E T) (hs : W ⊆ T) :
      Strong k E W := by
    refine ⟨h.1, ?_⟩
    intro s small p hx hy
    obtain ⟨x,y,l,r,arc⟩ := h.2 s small p hx hy
    exact ⟨x,y,l,r,(eqv x (hs l.1) y (hs r.1)).mp arc⟩
  by_cases wl : W ⊆ L
  · exact aL W nd wl (inside left wl)
  by_cases wr : W ⊆ R
  · exact aR W nd wr (inside right wr)
  -- Delete just the common vertices. An oversized S may contain exclusive vertices.
  let cut := S.filter (fun x => decide (x ∈ L ∧ x ∈ R))
  have cutmem (x : V) : x ∈ cut ↔ x ∈ L ∧ x ∈ R := by
    simp only [cut, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun t => ⟨overlap _ t.1 t.2,t⟩⟩
  have hc : cut.length < k := Nat.lt_of_le_of_lt (List.length_filter_le ..) few
  have miss {T : List V} (hn : ¬ W ⊆ T) : ∃ x ∈ W, x ∉ T := by
    apply Classical.byContradiction
    intro none
    exact hn (fun z hz => Classical.byContradiction (fun m => none ⟨z,hz,m⟩))
  obtain ⟨x,hx,xl⟩ := miss wl
  obtain ⟨y,hy,yr⟩ := miss wr
  have mem {z} (hz : z ∈ W) : z ∈ L ∨ z ∈ R := List.mem_append.mp (cover (sub hz))
  let p := fun z => decide (z ∉ L)
  obtain ⟨u,v,hu,hv,arc⟩ := h.2 cut hc p
    ⟨x,hx,fun t => xl ((cutmem x).mp t).1,by simp [p,xl]⟩
    ⟨y,hy,fun t => yr ((cutmem y).mp t).2,by simp [p,(mem hy).resolve_right yr]⟩
  have ul : u ∉ L := of_decide_eq_true hu.2.2
  have vl : v ∈ L := by simpa [p] using hv.2.2
  exact cross u ((mem hu.1).resolve_left ul) ul v vl (fun t => hv.2.1 ((cutmem v).mpr ⟨vl,t⟩)) arc

def glueArc [DecidableEq V] (L R : List V) (DL DR : Rel V) : Rel V := fun x y =>
  if x ∈ L ∧ y ∈ L then DL x y
  else if x ∈ R ∧ y ∈ R then DR x y else x ∈ L ∧ y ∈ R

instance [DecidableEq V] (L R : List V) (DL DR : Rel V) [DecidableRel DL] [DecidableRel DR] :
    DecidableRel (glueArc L R DL DR) := fun x y => by
  unfold glueArc
  split <;> first | infer_instance | (split <;> infer_instance)

theorem glue_spec [DecidableEq V] {k : Nat} {G DL DR : Rel V} {U L R S : List V}
    (simple : Simple G) (cover : U ⊆ L ++ R) (_subL : L ⊆ U) (_subR : R ⊆ U)
    (overlap : ∀ x ∈ L, x ∈ R → x ∈ S) (few : S.length < k)
    (cross : ∀ x ∈ R, x ∉ L → ∀ y ∈ L, y ∉ R → ¬ G x y)
    (cL : Completion G DL L) (aL : Avoid k DL L)
    (cR : Completion G DR R) (aR : Avoid k DR R)
    (same : ∀ x ∈ L, x ∈ R → ∀ y ∈ L, y ∈ R → (DL x y ↔ DR x y)) :
    let D := glueArc L R DL DR
    Completion G D U ∧ Avoid k D U ∧ Agrees D DL L ∧ Agrees D DR R := by
  let D := glueArc L R DL DR
  have left : Agrees D DL L := by intro x hx y hy; simp [D,glueArc,hx,hy]
  have right : Agrees D DR R := by
    intro x hx y hy
    by_cases t : x ∈ L ∧ y ∈ L
    · simpa [D,glueArc,t] using same x t.1 hx y t.2 hy
    · simp [D,glueArc,t,hx,hy]
  have back : ∀ x ∈ R, x ∉ L → ∀ y ∈ L, y ∉ R → ¬ D x y := by
    intro x _ xl y _ yr
    simp [D,glueArc,xl,yr]
  refine ⟨?_, avoid_glue cover overlap few left right back aL aR, left, right⟩
  have pair {x y} (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y) :
      (D x y ∨ D y x) ∧ ((D x y ∧ D y x) ↔ G x y) := by
    by_cases ll : x ∈ L ∧ y ∈ L
    · rw [left x ll.1 y ll.2, left y ll.2 x ll.1]
      exact ⟨cL.total _ ll.1 _ ll.2 ne, cL.both _ ll.1 _ ll.2⟩
    by_cases rr : x ∈ R ∧ y ∈ R
    · rw [right x rr.1 y rr.2, right y rr.2 x rr.1]
      exact ⟨cR.total _ rr.1 _ rr.2 ne, cR.both _ rr.1 _ rr.2⟩
    have mx := List.mem_append.mp (cover hx)
    have my := List.mem_append.mp (cover hy)
    by_cases xl : x ∈ L
    · have yl : y ∉ L := fun t => ll ⟨xl,t⟩
      have yr := my.resolve_left yl
      have xr : x ∉ R := fun t => rr ⟨t,yr⟩
      have ng : ¬ G x y := fun t => cross y yr yl x xl xr (simple.symm t)
      simp [D,glueArc,xl,yl,xr,yr,ng]
    · have xr := mx.resolve_left xl
      have yr : y ∉ R := fun t => rr ⟨xr,t⟩
      have yl := my.resolve_right yr
      simp [D,glueArc,xl,yl,xr,yr,cross x xr xl y yl yr]
  have irr : ∀ x ∈ U, ¬ D x x := by
    intro x hx
    rcases List.mem_append.mp (cover hx) with h | h
    · exact fun t => cL.loopless _ h ((left _ h _ h).mp t)
    · exact fun t => cR.loopless _ h ((right _ h _ h).mp t)
  refine ⟨irr, fun _ hx _ hy ne => (pair hx hy ne).1, ?_⟩
  intro x hx y hy
  by_cases h : x = y
  · subst y; exact iff_of_false (fun p => irr x hx p.1) (simple.loopless x)
  · exact (pair hx hy h).2

theorem glue_feasible {k : Nat} {G DL DR : Rel V} {U L R S : List V}
    (simple : Simple G) (cover : U ⊆ L ++ R) (_subL : L ⊆ U) (_subR : R ⊆ U)
    (overlap : ∀ x ∈ L, x ∈ R → x ∈ S) (few : S.length < k)
    (cross : ∀ x ∈ R, x ∉ L → ∀ y ∈ L, y ∉ R → ¬ G x y)
    (cL : Completion G DL L) (aL : Avoid k DL L)
    (cR : Completion G DR R) (aR : Avoid k DR R)
    (same : ∀ x ∈ L, x ∈ R → ∀ y ∈ L, y ∈ R → (DL x y ↔ DR x y)) :
    ∃ D, Completion G D U ∧ Avoid k D U ∧ Agrees D DL L ∧ Agrees D DR R := by
  classical
  exact ⟨glueArc L R DL DR,
    glue_spec simple cover _subL _subR overlap few cross cL aL cR aR same⟩

end DirectedCompletion
