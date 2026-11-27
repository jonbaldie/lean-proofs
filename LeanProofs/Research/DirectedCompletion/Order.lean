import LeanProofs.Research.DirectedCompletion.Basic

namespace DirectedCompletion

/-- Every vertex on the walk belongs to W and survives S. -/
inductive Walk (D : Rel V) (W S : List V) (x : V) : V → Prop where
  | start (mem : x ∈ W) (live : x ∉ S) : Walk D W S x x
  | step {u v} (init : Walk D W S x u) (arc : D u v) (mem : v ∈ W) (live : v ∉ S) :
      Walk D W S x v

theorem strong_iff_walks {k : Nat} {D : Rel V} {W : List V} :
    Strong k D W ↔ k < W.length ∧ ∀ S : List V, S.length < k →
      ∀ x ∈ W, x ∉ S → ∀ y ∈ W, y ∉ S → Walk D W S x y := by
  classical
  constructor
  · rintro ⟨size, cuts⟩
    refine ⟨size, ?_⟩
    intro S small x hx lx y hy ly
    apply Classical.byContradiction
    intro none
    let p := fun z => decide (Walk D W S x z)
    have start : Walk D W S x x := .start hx lx
    obtain ⟨a,b,ha,hb,ab⟩ := cuts S small p ⟨x,hx,lx,by simp [p,start]⟩
      ⟨y,hy,ly,by simp [p,none]⟩
    have reach : Walk D W S x b := .step (of_decide_eq_true ha.2.2) ab hb.1 hb.2.1
    simpa [p,reach] using hb.2.2
  · rintro ⟨size, walks⟩
    refine ⟨size, ?_⟩
    rintro S small p ⟨x,hx,lx,px⟩ ⟨y,hy,ly,py⟩
    have lift {v} (w : Walk D W S x v) : Side W S p true v ∨
        ∃ a b, Side W S p true a ∧ Side W S p false b ∧ D a b := by
      induction w with
      | start => exact Or.inl ⟨hx,lx,px⟩
      | @step u v _ arc hv lv ih =>
        rcases ih with prev | found
        · cases tag : p v with
          | true => exact Or.inl ⟨hv,lv,tag⟩
          | false => exact Or.inr ⟨u,v,prev,⟨hv,lv,tag⟩,arc⟩
        · exact Or.inr found
    exact (lift (walks S small x hx lx y hy ly)).resolve_left (fun h => by simp [Side,py] at h)

theorem avoid_order {D : Rel V} {U : List V} {k : Nat}
    (irr : ∀ x ∈ U, ¬ D x x)
    (trans : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, D x y → D y z → D x z)
    (hk : 0 < k) : Avoid k D U := by
  intro W nd sub h
  have ⟨size,walks⟩ := strong_iff_walks.mp h
  cases W with
  | nil => simp at size
  | cons x rest =>
    cases rest with
    | nil => simp at size; omega
    | cons y tail =>
      let W := x :: y :: tail
      have hx : x ∈ W := .head ..
      have hy : y ∈ W := .tail _ (.head ..)
      have ne : x ≠ y := by
        intro e
        exact (List.nodup_cons.mp nd).1 (by simp [e])
      have arc {a b} (ha : a ∈ W) (w : Walk D W [] a b) : b ∈ W ∧ (a = b ∨ D a b) := by
        induction w with
        | start => exact ⟨ha,Or.inl rfl⟩
        | @step u v _ uv hv _ ih =>
          refine ⟨hv, Or.inr ?_⟩
          rcases ih.2 with rfl | au
          · exact uv
          · exact trans _ (sub ha) _ (sub ih.1) _ (sub hv) au uv
      have xy := (arc hx (walks [] hk x hx (by simp) y hy (by simp))).2.resolve_left ne
      have yx := (arc hy (walks [] hk y hy (by simp) x hx (by simp))).2.resolve_left (Ne.symm ne)
      exact irr x (sub hx) (trans _ (sub hx) _ (sub hy) _ (sub hx) xy yx)

end DirectedCompletion
