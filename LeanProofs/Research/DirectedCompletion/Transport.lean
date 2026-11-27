import LeanProofs.Research.DirectedCompletion.Basic

namespace DirectedCompletion

theorem strong_map {A B : Type} {D : Rel A} {E : Rel B} {W : List A}
    (f : A → B) (g : B → A) (inv : ∀ x ∈ W, g (f x) = x)
    (arc : ∀ x ∈ W, ∀ y ∈ W, D x y → E (f x) (f y))
    (h : Strong k D W) : Strong k E (W.map f) := by
  classical
  refine ⟨by simpa using h.1, ?_⟩
  intro S small p left right
  let T := (S.filter fun y => decide (f (g y) = y)).map g
  have few : T.length < k := by
    simpa [T] using Nat.lt_of_le_of_lt (List.length_filter_le _ S) small
  have mem : ∀ x ∈ W, x ∈ T ↔ f x ∈ S := by
    intro x hx
    constructor
    · intro hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      obtain ⟨hs, he⟩ := List.mem_filter.mp hy
      simpa [of_decide_eq_true he] using hs
    · intro hs
      exact List.mem_map.mpr ⟨f x, List.mem_filter.mpr ⟨hs, by simp [inv x hx]⟩, inv x hx⟩
  have down (b) (w : ∃ y, Side (W.map f) S p b y) :
      ∃ x, Side W T (fun x => p (f x)) b x := by
    obtain ⟨y, hy, hs, hp⟩ := w
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact ⟨x, hx, fun h' => hs ((mem x hx).mp h'), hp⟩
  obtain ⟨x,y,hx,hy,e⟩ := h.2 T few _ (down _ left) (down _ right)
  have up (b) {z} (hz : Side W T (fun i => p (f i)) b z) : Side (W.map f) S p b (f z) :=
    ⟨List.mem_map.mpr ⟨z,hz.1,rfl⟩, fun h' => hz.2.1 ((mem z hz.1).mpr h'), hz.2.2⟩
  exact ⟨f x, f y, up _ hx, up _ hy, arc _ hx.1 _ hy.1 e⟩

theorem avoid_transfer {A B : Type} {D : Rel A} {E : Rel B} {U : List A} {T : List B}
    (f : A → B) (g : B → A) (inv : ∀ x ∈ U, g (f x) = x)
    (inside : ∀ x ∈ U, f x ∈ T)
    (arc : ∀ x ∈ U, ∀ y ∈ U, D x y → E (f x) (f y))
    (h : Avoid k E T) : Avoid k D U := by
  intro W dw sub strong
  have nd (L : List A) (dist : L.Nodup) (le : L ⊆ U) : (L.map f).Nodup := by
    induction L with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨fresh,ds⟩ := List.nodup_cons.mp dist
      refine List.nodup_cons.mpr ⟨?_, ih ds (fun _ hm => le (by simp [hm]))⟩
      intro hi
      obtain ⟨y,hy,eq⟩ := List.mem_map.mp hi
      have hxy : y = x := (inv _ (le (by simp [hy]))).symm.trans
        ((congrArg g eq).trans (inv _ (le (by simp))))
      exact fresh (hxy ▸ hy)
  have nod := nd W dw sub
  apply h (W.map f) nod (by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hj
    exact inside _ (sub hx))
  exact strong_map f g (fun x hx => inv x (sub hx))
    (fun x hx y hy => arc x (sub hx) y (sub hy)) strong

end DirectedCompletion
