import LeanProofs.Research.TwoOmissions.Basic

namespace TwoOmissions

private def imageVal (m i : Nat) : Nat :=
  if i = 0 then 2*m-3 else
  if i = 2*m-4 then 2*m-1 else
  if i = 2*m-3 then 1 else
  if i = 2*m-2 ∨ i = 2*m-1 then m else
  if i = m-1 then 2*m-2 else i+1

private def preimageVal (m j : Nat) : Nat :=
  if j = 2*m-3 then 0 else
  if j = 2*m-1 then 2*m-4 else
  if j = 1 then 2*m-3 else
  if j = 2*m-2 then m-1 else j-1

private theorem inverse_right {m j : Nat} (hm : 4 ≤ m) (hj : j < 2*m)
    (h0 : j ≠ 0) (hd : j ≠ m) : imageVal m (preimageVal m j) = j := by
  unfold preimageVal
  split <;> (try split) <;> (try split) <;> (try split) <;>
    unfold imageVal <;> repeat' first | split | omega

private theorem inverse_left {m i : Nat} (hm : 4 ≤ m)
    (hd : imageVal m i ≠ m) : preimageVal m (imageVal m i) = i := by
  unfold imageVal at *
  repeat' first | split at * | (unfold preimageVal; repeat' first | split | omega)

def witness (m : Nat) (hm : 4 ≤ m) : Automaton (2*m) where
  a x := ⟨imageVal m x.val, by
    have := x.isLt
    unfold imageVal
    repeat' first | split | omega⟩
  p := ⟨2*m-2, by omega⟩
  q := ⟨2*m-1, by omega⟩
  t := ⟨m, by omega⟩
  ne h := by have := congrArg Fin.val h; dsimp at this; omega
  miss x := by
    dsimp
    unfold imageVal
    repeat' first | split | omega
  dup x := by
    simp only [Fin.ext_iff]
    unfold imageVal
    repeat' first | split | omega
  single y h0 ht := by
    have hy := y.isLt
    have hd : y.val ≠ m := fun h => ht (Fin.ext h)
    let i : Q (2*m) := ⟨preimageVal m y.val, by
      unfold preimageVal
      repeat' first | split | omega⟩
    refine ⟨i, Fin.ext (inverse_right hm hy h0 hd), ?_⟩
    intro z hz
    have he : imageVal m z.val = y.val := congrArg Fin.val hz
    have hne : imageVal m z.val ≠ m := he ▸ hd
    exact Fin.ext (((inverse_left hm hne).symm).trans (congrArg (preimageVal m) he))

theorem witness_one_preimage {m : Nat} (hm : 4 ≤ m) (x : Q (2*m))
    (hx : x.val = 2*m-3) : ((witness m hm).a x).val = 1 := by
  change imageVal m x.val = _
  rw [hx]
  unfold imageVal
  repeat' first | split | omega

theorem witness_last_preimage {m : Nat} (hm : 4 ≤ m) (x : Q (2*m))
    (hx : x.val = 2*m-4) : ((witness m hm).a x).val = 2*m-1 := by
  change imageVal m x.val = _
  rw [hx]
  unfold imageVal
  repeat' first | split | omega

private def WordMap (A : Automaton n) (f : Q n → Q n) : Prop :=
  ∀ {k H}, Reach A k H → ∃ l, Reach A l (fun y => ∀ x, f x = y → H x)

private def extendMap (A : Automaton n) (f : Q n → Q n) (j : Nat) : Q n → Q n :=
  fun x => A.a (rot (f x) j)

private theorem extendWord {A : Automaton n} {f : Q n → Q n} (h : WordMap A f) (j : Nat) :
    WordMap A (extendMap A f j) := by
  intro k H hR
  obtain ⟨l, hg⟩ := h hR
  let G : Q n → Prop := fun y => ∀ x, rot (f x) j = y → H x
  have hg' : Reach A (l+j) G := rotateReach hg j (fun y => by simp only [G, rot_inj])
  have e : stepA A G = (fun y => ∀ x, extendMap A f j x = y → H x) := by
    funext y
    apply propext
    constructor
    · intro h' x hx
      exact h' _ hx x rfl
    · intro h' u hu x hx
      exact h' x ((congrArg A.a hx).trans hu)
  exact ⟨_, e ▸ Reach.a hg'⟩

private theorem hasInput (A : Automaton n) (y : Q n) (hy : y.val ≠ 0) :
    ∃ x, x ≠ A.q ∧ A.a x = y := by
  by_cases hd : y = A.t
  · exact ⟨A.p, A.ne, (pImage A).trans hd.symm⟩
  · obtain ⟨x, hx, _⟩ := A.single y hy hd
    exact ⟨x, fun e => hd (hx.symm.trans (e ▸ qImage A)), hx⟩

private theorem extendSurj (A : Automaton n) (f : Q n → Q n)
    (h : ∀ y : Q n, y.val ≠ 0 → ∃ x, f x = y) :
    ∀ y : Q n, y.val ≠ 0 → ∃ x, extendMap A f A.q.val x = y := by
  intro y hy
  obtain ⟨u, hu, ha⟩ := hasInput A y hy
  obtain ⟨v, hv⟩ := rot_surj u A.q.val
  have hn : v.val ≠ 0 := by
    intro h0
    apply hu
    exact hv ▸ Fin.ext (by simp [rot, h0, Nat.mod_eq_of_lt A.q.isLt])
  obtain ⟨x, hx⟩ := h v hn
  exact ⟨x, by simp only [extendMap, hx, hv, ha]⟩

private theorem witnessEdgeEnd {m : Nat} (hm : 4 ≤ m) (z : Q (2*m)) (hz : z.val = m) :
    let A := witness m hm
    (A.a (rot (A.a (rot z A.q.val)) A.q.val)).val = 1 := by
  dsimp only
  have r₁ : (rot z (2*m-1)).val = m-1 := by
    change (z.val + (2*m-1)) % (2*m) = m-1
    rw [hz, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have h₁ : ((witness m hm).a (rot z (2*m-1))).val = 2*m-2 := by
    change imageVal m _ = _
    rw [r₁]
    unfold imageVal
    repeat' first | split | omega
  apply witness_one_preimage
  change (((witness m hm).a (rot z (2*m-1))).val + (2*m-1)) % (2*m) = 2*m-3
  rw [h₁, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- The word a (b^(2m−1) a)² omits zero and doubles state one. -/
theorem witnessUnitEdge (m : Nat) (hm : 4 ≤ m) : UnitEdge (witness m hm) := by
  let A := witness m hm
  let g := extendMap A A.a A.q.val
  let f := extendMap A g A.q.val
  have hword : WordMap A A.a := fun h => ⟨_, Reach.a h⟩
  have hs : ∀ y : Q (2*m), y.val ≠ 0 → ∃ x, A.a x = y := by
    intro y hy
    obtain ⟨x, _, hx⟩ := hasInput A y hy
    exact ⟨x, hx⟩
  refine ⟨f, A.p, A.q, extendWord (extendWord hword _) _, A.ne, fun x => A.miss _, ?_, ?_,
    extendSurj A g (extendSurj A A.a hs)⟩
  · exact witnessEdgeEnd hm (A.a A.p) (congrArg Fin.val (pImage A))
  · exact witnessEdgeEnd hm (A.a A.q) (congrArg Fin.val (qImage A))

end TwoOmissions
