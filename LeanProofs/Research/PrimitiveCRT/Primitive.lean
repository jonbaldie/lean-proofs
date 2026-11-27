import LeanProofs.Research.PrimitiveCRT.Model

namespace LeanProofs.Research.PrimitiveCRT

def SameResidues (m : Nat) (U V : List Nat) : Prop :=
  (U.map (· % m)).Perm (V.map (· % m))

structure PrimitivePair (p q : Nat) (U V : List Nat) : Prop where
  uniqueA : U.Nodup
  uniqueB : V.Nodup
  disjoint : ∀ x ∈ U, x ∉ V
  nonempty : 0 < U.length
  rows : SameResidues p U V
  cols : SameResidues q U V
  minimal : ∀ S T : List Nat, S.Nodup → T.Nodup → S ⊆ U → T ⊆ V →
    0 < S.length → SameResidues p S T → SameResidues q S T → U.length ≤ S.length

private theorem ofFn_nodup_of_inj {f : Fin k → Nat}
    (h : ∀ i j, f i = f j → i = j) : (List.ofFn f).Nodup := by
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj eq
  simp only [List.getElem_ofFn] at eq
  exact congrArg Fin.val (h _ _ eq)

private theorem next_last (h : 0 < k+1) : next h (Fin.last k) = 0 := by
  apply Fin.ext
  simp [next]

private theorem next_castSucc (h : 0 < k+1) (i : Fin k) : next h i.castSucc = i.succ := by
  apply Fin.ext
  simp [next, Nat.mod_eq_of_lt (show i.val+1 < k+1 by omega)]

private theorem shift_perm (h : 0 < k) (f : Fin k → Nat) :
    (List.ofFn f).Perm (List.ofFn (fun i => f (next h i))) := by
  cases k with
  | zero => omega
  | succ k =>
    conv => lhs; rw [List.ofFn_succ]
    conv => rhs; rw [List.ofFn_succ_last]
    simp only [next_castSucc, next_last]
    exact List.perm_append_comm (l₁ := [f 0])

private theorem next_ne (hk : 2 ≤ k) (h : 0 < k) (i : Fin k) : i ≠ next h i := by
  intro he
  have e := congrArg Fin.val he
  change i.val = (i.val+1)%k at e
  by_cases ht : i.val+1 < k
  · rw [Nat.mod_eq_of_lt ht] at e; omega
  · have ht' : i.val+1 = k := by omega
    rw [ht', Nat.mod_self] at e
    omega

private theorem successor_closed {P : Fin k → Prop} (h : 0 < k)
    (step : ∀ i, P i → P (next h i)) (a : Fin k) (ha : P a) : ∀ j, P j := by
  have walk (d : Nat) : P ⟨(a.val+d)%k, Nat.mod_lt _ h⟩ := by
    induction d with
    | zero => simpa [Nat.mod_eq_of_lt a.isLt] using ha
    | succ d ih =>
      have s := step _ ih
      simpa only [next, Nat.mod_add_mod, Nat.add_assoc] using s
  intro j
  have eq : a.val + (k - a.val + j.val) = k+j.val := by omega
  simpa only [eq, Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt] using walk (k-a.val+j.val)

theorem SiteCycle.primitivePair (C : SiteCycle p q n k) (hk : 2 ≤ k) :
    PrimitivePair p q (List.ofFn C.A) (List.ofFn C.B) := by
  have ia : ∀ i j, C.A i = C.A j → i = j := fun i j h =>
    C.colInj i j (congrArg (· % q) h)
  have ib : ∀ i j, C.B i = C.B j → i = j := fun i j h =>
    C.colInj i j (by rw [C.colMatch, C.colMatch, h])
  refine ⟨ofFn_nodup_of_inj ia, ofFn_nodup_of_inj ib, ?_, by simpa using C.pos, ?_, ?_, ?_⟩
  · intro x hx hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨j, he⟩ := List.mem_ofFn.mp hy
    have eq : j = i := C.colInj _ _ (by rw [C.colMatch j, he])
    subst j
    exact next_ne hk C.pos i (C.rowInj _ _ (by rw [← C.rowNext, he]))
  · unfold SameResidues
    simpa only [List.map_ofFn, Function.comp_def, C.rowNext] using
      shift_perm C.pos (fun i => C.A i % p)
  · unfold SameResidues
    simp only [List.map_ofFn, Function.comp_def, C.colMatch, List.Perm.refl]
  · intro S T _ _ hs ht hpos hr hc
    have hstep (i : Fin k) (hm : C.A i ∈ S) : C.A (next C.pos i) ∈ S := by
      have mc := hc.mem_iff.mp (List.mem_map_of_mem (f := (· % q)) hm)
      obtain ⟨b, hb, e⟩ := List.mem_map.mp mc
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (ht hb)
      have ij := C.colInj j i (by rw [C.colMatch j, e]); subst j
      have mr := hr.mem_iff.mpr (List.mem_map_of_mem (f := (· % p)) hb)
      obtain ⟨a, ha, e⟩ := List.mem_map.mp mr
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (hs ha)
      have ij := C.rowInj j (next C.pos i) (e.trans (C.rowNext _))
      rwa [← ij]
    obtain ⟨a, ha⟩ : ∃ a, a ∈ S := by cases S <;> simp_all
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (hs ha)
    apply (ofFn_nodup_of_inj ia).length_le_of_subset
    intro a hm
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hm
    exact successor_closed C.pos hstep i ha j

private inductive Path (p q : Nat) : Nat → Nat → List Nat → List Nat → Prop where
  | nil : Path p q s s [] []
  | cons {a b s t A B} : a % p = s → a % q = b % q → Path p q (b % p) t A B →
      Path p q s t (a :: A) (b :: B)

private theorem Path.maps (w : Path p q s t A B) :
    (s :: B.map (· % p) = A.map (· % p) ++ [t]) ∧
    A.map (· % q) = B.map (· % q) := by
  induction w with
  | nil => simp
  | cons hs hc _ ih => simp [hs, hc, ih.1, ih.2]

private theorem Path.balance (w : Path p q s s A B) : SameResidues p A B ∧ SameResidues q A B := by
  have hr := (List.Perm.of_eq w.maps.1).trans
    (List.perm_append_comm (l₂ := [s]))
  exact ⟨hr.cons_inv.symm, .of_eq w.maps.2⟩

private def Part (X U : List Nat) := ∃ R, U.Perm (X ++ R)

private theorem Part.empty (U : List Nat) : Part [] U := ⟨U, .rfl⟩

private theorem Part.consErase (h : a ∈ U) (w : Part X (U.erase a)) : Part (a::X) U := by
  obtain ⟨R, hr⟩ := w
  exact ⟨R, (List.perm_cons_erase h).trans (hr.cons _)⟩

private theorem Part.subset (h : Part X U) : X ⊆ U := by
  obtain ⟨R, hr⟩ := h
  exact List.Subset.trans (List.subset_append_left _ _) hr.symm.subset

private theorem Part.nodup (h : Part X U) (hu : U.Nodup) : X.Nodup := by
  obtain ⟨R, hr⟩ := h
  exact List.nodup_append.mp (hu.perm hr) |>.1

private theorem Part.perm_of_ge (h : Part X U) (hl : U.length ≤ X.length) : U.Perm X := by
  obtain ⟨R, hr⟩ := h
  have he := hr.length_eq
  simp at he
  have : R = [] := List.eq_nil_of_length_eq_zero (by omega)
  simpa [this] using hr

private def Deficit (p s t : Nat) (U V : List Nat) :=
  (s :: V.map (· % p)).Perm (t :: U.map (· % p))

private theorem removePair (hr : Deficit p s t U V) (hc : SameResidues q U V)
    (hu : a ∈ U) (ha : a % p = s) :
    ∃ b ∈ V, a % q = b % q ∧ Deficit p (b % p) t (U.erase a) (V.erase b) ∧
      SameResidues q (U.erase a) (V.erase b) := by
  obtain ⟨b,hb,eq⟩ := List.mem_map.mp (hc.mem_iff.mp (List.mem_map_of_mem (f := (· % q)) hu))
  refine ⟨b, hb, eq.symm, ?_, ?_⟩
  · have hU := (List.perm_cons_erase hu).map (· % p)
    have hV := (List.perm_cons_erase hb).map (· % p)
    have h := (hV.symm.cons s).trans (hr.trans (hU.cons t))
    simp only [List.map_cons, ha] at h
    exact (h.trans (.swap s t _)).cons_inv
  · have hU := (List.perm_cons_erase hu).map (· % q)
    have hV := (List.perm_cons_erase hb).map (· % q)
    have h := hU.symm.trans (hc.trans hV)
    simp only [List.map_cons, eq] at h
    exact h.cons_inv

private theorem follow (U V : List Nat) (s t : Nat) (hr : Deficit p s t U V)
    (hc : SameResidues q U V) :
    ∃ X Y, Path p q s t X Y ∧ Part X U ∧ Part Y V := by
  by_cases e : s = t
  · subst t
    exact ⟨[], [], .nil, .empty _, .empty _⟩
  · have hm := hr.mem_iff.mp (List.mem_cons_self (a := s) (l := V.map (· % p)))
    obtain ⟨a, ha, he⟩ := List.mem_map.mp (List.mem_cons.mp hm |>.resolve_left e)
    obtain ⟨b, hb, hc', hr', hc''⟩ := removePair hr hc ha he
    obtain ⟨X, Y, w, hX, hY⟩ := follow (U.erase a) (V.erase b) (b%p) t hr' hc''
    exact ⟨a::X, b::Y, .cons he hc' w, hX.consErase ha, hY.consErase hb⟩
termination_by U.length
decreasing_by
  have he := (List.perm_cons_erase ha).length_eq
  simp only [List.length_cons] at he
  omega

private theorem closed_of_primitive (H : PrimitivePair p q U V) :
    ∃ s X Y, U.Perm X ∧ V.Perm Y ∧ Path p q s s X Y := by
  obtain ⟨a, ha⟩ : ∃ a, a ∈ U := by have := H.nonempty; cases U <;> simp_all
  have hr : Deficit p (a%p) (a%p) U V := H.rows.symm.cons _
  obtain ⟨b, hb, he, hr', hc'⟩ := removePair hr H.cols ha rfl
  obtain ⟨X, Y, w, hX, hY⟩ := follow _ _ _ _ hr' hc'
  have walk := w.cons (a := a) rfl he
  have ex := hX.consErase ha
  have ey := hY.consErase hb
  have limit := H.minimal _ _ (ex.nodup H.uniqueA) (ey.nodup H.uniqueB)
    ex.subset ey.subset (by simp) walk.balance.1 walk.balance.2
  have total := H.rows.length_eq
  have part := walk.balance.1.length_eq
  simp only [List.length_map] at total part
  exact ⟨_, _, _, ex.perm_of_ge limit, ey.perm_of_ge (by omega), walk⟩

private theorem Path.prefixBefore (w : Path p q s t A B) (hm : u ∈ A.map (· % p)) :
    ∃ X Y, Path p q s u X Y ∧ X.Sublist A ∧ Y.Sublist B ∧ X.length < A.length := by
  induction w with
  | nil => simp at hm
  | @cons a b s t A B hs hq tail ih =>
    by_cases e : s = u
    · subst u
      exact ⟨[], [], .nil, List.nil_sublist _, List.nil_sublist _, by simp⟩
    · have hm' : u ∈ A.map (· % p) := (List.mem_cons.mp hm).resolve_left (fun he => e (hs.symm.trans he.symm))
      obtain ⟨X,Y,front,hX,hY,hlt⟩ := ih hm'
      exact ⟨a::X,b::Y,.cons hs hq front,hX.cons_cons _,hY.cons_cons _,by simpa using hlt⟩

private theorem Path.loopOfRepeat (w : Path p q s t A B) (hd : ¬ (A.map (· % p)).Nodup) :
    ∃ u X Y, Path p q u u X Y ∧ X.Sublist A ∧ Y.Sublist B ∧
      0 < X.length ∧ X.length < A.length := by
  induction w with
  | nil => simp at hd
  | @cons a b s t A B hs hq tail ih =>
    by_cases hrep : s ∈ A.map (· % p)
    · obtain ⟨X,Y,front,hX,hY,hlt⟩ := tail.prefixBefore hrep
      exact ⟨s,a::X,b::Y,.cons hs hq front,hX.cons_cons _,hY.cons_cons _,by simp,by simpa using hlt⟩
    · have hd' : ¬ (A.map (· % p)).Nodup := by
        simpa [List.nodup_cons, hs, hrep] using hd
      obtain ⟨u,X,Y,front,hX,hY,hp,hlt⟩ := ih hd'
      exact ⟨u,X,Y,front,hX.cons _,hY.cons _,hp,by simp; omega⟩

theorem PrimitivePair.uniqueRows (H : PrimitivePair p q U V) :
    (U.map (· % p)).Nodup := by
  obtain ⟨s,A,B,hA,hB,w⟩ := closed_of_primitive H
  apply (hA.map (· % p)).nodup_iff.mpr
  apply Classical.byContradiction
  intro hd
  obtain ⟨u,X,Y,loop,hX,hY,hp,hlt⟩ := w.loopOfRepeat hd
  have lb := H.minimal _ _ (hX.nodup (hA.nodup H.uniqueA)) (hY.nodup (hB.nodup H.uniqueB))
    (List.Subset.trans hX.subset hA.symm.subset) (List.Subset.trans hY.subset hB.symm.subset)
    hp loop.balance.1 loop.balance.2
  have := hA.length_eq
  omega

private theorem PrimitivePair.swapModuli (H : PrimitivePair p q U V) : PrimitivePair q p U V :=
  { H with
    rows := H.cols
    cols := H.rows
    minimal := fun S T hS hT hs ht l hc hr => H.minimal S T hS hT hs ht l hr hc }

theorem PrimitivePair.uniqueColumns (H : PrimitivePair p q U V) :
    (U.map (· % q)).Nodup := H.swapModuli.uniqueRows

private theorem rowAtNext (w : Path p q s s A B) (hA : A.length = k) (hB : B.length = k)
    (hk : 0 < k) (i : Fin k) :
    B[i.val]'(by omega) % p = A[(next hk i).val]'(by have := (next hk i).isLt; omega) % p := by
  have hi : i.val+1 < (s :: B.map (· % p)).length := by simp; omega
  have he := List.getElem_of_eq w.maps.1 hi
  rw [List.getElem_cons_succ, List.getElem_map] at he
  by_cases hlt : i.val+1 < k
  · rw [List.getElem_append_left (by simp; omega), List.getElem_map] at he
    simpa [next, Nat.mod_eq_of_lt hlt] using he
  · have eq : i.val+1 = k := by omega
    rw [List.getElem_append_right (by simp; omega)] at he
    have last : B[i.val] % p = s := by simpa [eq,hA] using he
    have first := List.getElem_of_eq (i := 0) w.maps.1 (by simp)
    rw [List.getElem_append_left (by simp; omega), List.getElem_map] at first
    simpa [next, eq] using last.trans first

theorem PrimitivePair.exists_siteCycle (H : PrimitivePair p q U V)
    (hu : ∀ a ∈ U, a < n) (hv : ∀ b ∈ V, b < n) :
    ∃ C : SiteCycle p q n U.length, U.Perm (List.ofFn C.A) ∧ V.Perm (List.ofFn C.B) := by
  obtain ⟨s,X,Y,hX,hY,w⟩ := closed_of_primitive H
  have lx := hX.length_eq.symm
  have ly : Y.length = U.length := by
    have e := H.rows.length_eq
    simp only [List.length_map] at e
    exact hY.length_eq.symm.trans e.symm
  let a (i : Fin U.length) := X[i.val]'(by omega)
  let b (i : Fin U.length) := Y[i.val]'(by omega)
  have uniqueAt (m : Nat) (hn : (U.map (· % m)).Nodup) (i j : Fin U.length) :
      a i % m = a j % m → i = j := by
    intro he
    apply Fin.ext
    apply (hn.perm (hX.map (· % m))).eq_of_getElem_eq (by simp; omega) (by simp; omega)
    simpa [a] using he
  let C : SiteCycle p q n U.length := {
    pos := H.nonempty
    A := a
    B := b
    boundA := fun _ => hu _ (hX.symm.subset (List.mem_of_getElem rfl))
    boundB := fun _ => hv _ (hY.symm.subset (List.mem_of_getElem rfl))
    colMatch := fun i => by
      have he := List.getElem_of_eq (i := i.val) w.maps.2 (by simp; omega)
      simpa [a,b] using he
    rowNext := rowAtNext w lx ly H.nonempty
    rowInj := uniqueAt _ H.uniqueRows
    colInj := uniqueAt _ H.uniqueColumns }
  refine ⟨C, ?_, ?_⟩
  · change U.Perm (List.ofFn a)
    have h : X = List.ofFn a := by apply List.ext_getElem <;> simp [a,lx]
    rwa [← h]
  · change V.Perm (List.ofFn b)
    have h : Y = List.ofFn b := by apply List.ext_getElem <;> simp [b,ly]
    rwa [← h]

end LeanProofs.Research.PrimitiveCRT
