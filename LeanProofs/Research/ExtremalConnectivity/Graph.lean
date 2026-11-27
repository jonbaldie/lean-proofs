import Lean

namespace ExtremalConnectivity

structure Graph (V : Type u) where
  adj : V → V → Prop
  symm : ∀ {x y}, adj x y → adj y x
  loopless : ∀ x, ¬ adj x x

namespace Graph

variable {V : Type u} (G : Graph V)

def Independent (A : List V) : Prop :=
  A.Nodup ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ G.adj x y

def IndependenceNumber (a : Nat) : Prop :=
  (∃ A, G.Independent A ∧ A.length = a) ∧ ∀ A, G.Independent A → A.length ≤ a

def KConnected (n k : Nat) : Prop :=
  k < n ∧ ∀ (A B : List V), A.Nodup → B.Nodup → A ≠ [] → B ≠ [] →
    (∀ x ∈ A, x ∉ B) → (∀ x ∈ A, ∀ y ∈ B, ¬ G.adj x y) →
    A.length + B.length ≤ n - k

inductive Reach (allowed : V → Prop) (x : V) : V → Prop where
  | refl (hx : allowed x) : Reach allowed x x
  | step {y z} : Reach allowed x y → G.adj y z → allowed z → Reach allowed x z

private theorem split_length (L : List V) (p : V → Prop) [DecidablePred p] :
    (L.filter (fun x => decide (p x))).length +
      (L.filter (fun x => decide (¬ p x))).length = L.length := by
  classical
  induction L with
  | nil => rfl
  | cons x xs ih => by_cases h : p x <;> simp [h] at * <;> omega

theorem kConnected_iff_reach {n k : Nat} :
    G.KConnected n k ↔ k < n ∧ ∀ (U : List V), U.Nodup → n < k + U.length →
      ∀ x ∈ U, ∀ y ∈ U, G.Reach (· ∈ U) x y := by
  classical
  constructor
  · rintro ⟨hn, cuts⟩
    refine ⟨hn, ?_⟩
    intro U du size x hx y hy
    let p := G.Reach (· ∈ U) x
    let A := U.filter fun z => decide (p z)
    let B := U.filter fun z => decide (¬ p z)
    apply Classical.byContradiction
    intro h
    have ax : x ∈ A := List.mem_filter.mpr ⟨hx, decide_eq_true (.refl hx)⟩
    have by' : y ∈ B := List.mem_filter.mpr ⟨hy, decide_eq_true h⟩
    have bound := cuts A B (du.filter _) (du.filter _) (List.ne_nil_of_mem ax)
      (List.ne_nil_of_mem by') (by
        intro z za zb
        exact (of_decide_eq_true (List.mem_filter.mp zb).2) (of_decide_eq_true (List.mem_filter.mp za).2))
      (by
        intro v va w wb edge
        have prev : p v := of_decide_eq_true (List.mem_filter.mp va).2
        have next : p w := .step prev edge (List.mem_filter.mp wb).1
        exact (of_decide_eq_true (List.mem_filter.mp wb).2) next)
    have eq : A.length + B.length = U.length := split_length _ _
    omega
  · rintro ⟨hn, reach⟩
    refine ⟨hn, ?_⟩
    intro A B da db an bn sep anti
    apply Classical.byContradiction
    intro small
    obtain ⟨a, ha⟩ := A.exists_mem_of_ne_nil an
    obtain ⟨b, hb⟩ := B.exists_mem_of_ne_nil bn
    have dn : (A ++ B).Nodup := List.nodup_append.mpr
      ⟨da, db, fun x hx y hy e => sep x hx (e ▸ hy)⟩
    have walk := reach (A ++ B) dn (by simp; omega) a (by simp [ha]) b (by simp [hb])
    have side : b ∈ A := by
      clear hb
      induction walk with
      | refl => exact ha
      | step _ e hz ih =>
        rcases List.mem_append.mp hz with az | bz
        · exact az
        · exact False.elim (anti _ ih _ bz e)
    exact sep b side hb

theorem reach_after_deleting {vs D : List V} {k : Nat} (complete : ∀ z, z ∈ vs)
    (distinct : vs.Nodup) (connected : G.KConnected vs.length k) (few : D.length < k)
    {x y : V} (hx : x ∉ D) (hy : y ∉ D) : G.Reach (· ∉ D) x y := by
  classical
  let U := vs.filter fun z => decide (z ∉ D)
  have sub : vs.filter (fun z => decide (z ∈ D)) ⊆ D :=
    fun _ hz => of_decide_eq_true (List.mem_filter.mp hz).2
  have small := List.Nodup.length_le_of_subset (distinct.filter _) sub
  have part : (vs.filter (fun z => decide (z ∈ D))).length + U.length = vs.length :=
    split_length vs (· ∈ D)
  have size : vs.length < k + U.length := by omega
  have walk := (G.kConnected_iff_reach.mp connected).2 U (distinct.filter _) size x
    (List.mem_filter.mpr ⟨complete x, decide_eq_true hx⟩) y
    (List.mem_filter.mpr ⟨complete y, decide_eq_true hy⟩)
  clear hy
  induction walk with
  | refl => exact .refl hx
  | step _ e hz ih => exact .step ih e (of_decide_eq_true (List.mem_filter.mp hz).2)

noncomputable def degree (vs : List V) (x : V) : Nat := by
  classical exact (vs.filter fun y => decide (G.adj x y)).length

noncomputable def edgeCount : List V → Nat
  | [] => 0
  | x :: xs => G.degree xs x + edgeCount xs

@[simp] theorem degree_nil (x : V) : G.degree [] x = 0 := rfl

theorem degree_cons (x y : V) (xs : List V) :
    G.degree (y :: xs) x = G.degree xs x + @ite _ (G.adj x y) (Classical.propDecidable _) 1 0 := by
  classical
  by_cases h : G.adj x y <;> simp [degree, h]

private theorem tail_sum (xs ys : List V) (x : V) :
    (ys.map (G.degree (x :: xs))).sum = (ys.map (G.degree xs)).sum + G.degree ys x := by
  classical
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons, G.degree_cons, ih]
    by_cases h : G.adj x y
    · simp [h, G.symm h]; omega
    · have h' : ¬ G.adj y x := fun a => h (G.symm a)
      simp [h, h']; omega

theorem handshake (vs : List V) :
    (vs.map (G.degree vs)).sum = 2 * G.edgeCount vs := by
  classical
  induction vs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, edgeCount, G.degree_cons, ite_eq_right (G.loopless x),
      Nat.add_zero, G.tail_sum, ih]
    omega

open Classical in
private theorem split_nonneighbors (vs : List V) (x : V) :
    G.degree vs x + ((vs.filter fun y => decide (y ≠ x ∧ ¬ G.adj x y))).length +
      ((vs.filter fun y => decide (y = x))).length = vs.length := by
  classical
  induction vs with
  | nil => simp
  | cons y ys ih =>
    by_cases e : y = x
    · subst y; simp [G.degree_cons, G.loopless] at *; omega
    · by_cases h : G.adj x y <;> simp [e, h, G.degree_cons] at * <;> omega

theorem singleton_cut_bound {vs B : List V} {x : V} (complete : ∀ z, z ∈ vs)
    (distinct : vs.Nodup) (oneSide : B.Nodup) (sep : x ∉ B)
    (anti : ∀ y ∈ B, ¬ G.adj x y) : B.length + 1 + G.degree vs x ≤ vs.length := by
  classical
  have sub : B ⊆ vs.filter (fun y => decide (y ≠ x ∧ ¬ G.adj x y)) := by
    intro y hy
    exact List.mem_filter.mpr ⟨complete y, decide_eq_true ⟨fun e => sep (e ▸ hy), anti y hy⟩⟩
  have le := oneSide.length_le_of_subset sub
  have h := G.split_nonneighbors vs x
  rw [List.filter_eq, distinct.count_of_mem (complete x)] at h
  simp only [List.length_replicate] at h
  omega

theorem degree_of_connected {vs : List V} {k : Nat} (distinct : vs.Nodup)
    (connected : G.KConnected vs.length k) {x : V} (mem : x ∈ vs) :
    k ≤ G.degree vs x := by
  classical
  let B := vs.filter fun y => decide (y ≠ x ∧ ¬ G.adj x y)
  have hs := G.split_nonneighbors vs x
  have singleton : (vs.filter fun y => decide (y = x)) = [x] := by
    rw [List.filter_eq]
    suffices vs.count x = 1 by simp [this]
    exact distinct.count_of_mem mem
  change G.degree vs x + B.length + _ = vs.length at hs
  rw [singleton] at hs
  by_cases b : B = []
  · simp [b] at hs
    have := connected.1
    omega
  · have cut := connected.2 [x] B (by simp) (distinct.filter _) (by simp) b
      (by intro y hy; simp only [List.mem_singleton] at hy; subst y; simp [B])
      (by intro y hy z hz; simp only [List.mem_singleton] at hy; subst y
          have hz' : z ≠ x ∧ ¬ G.adj x z := (of_decide_eq_true (List.mem_filter.mp hz).2)
          exact hz'.2)
    simp at cut hs
    have := connected.1
    omega

private theorem sum_lower (f : V → Nat) (vs : List V) (k : Nat)
    (h : ∀ x ∈ vs, k ≤ f x) : k * vs.length ≤ (vs.map f).sum := by
  induction vs with
  | nil => simp
  | cons x xs ih =>
    have := ih (fun y hy => h y (by simp [hy]))
    have := h x (by simp)
    simp only [List.length_cons, Nat.mul_succ, List.map_cons, List.sum_cons]
    omega

theorem edge_lower_bound {vs : List V} {k : Nat} (distinct : vs.Nodup)
    (connected : G.KConnected vs.length k) :
    (k * vs.length + 1) / 2 ≤ G.edgeCount vs := by
  have h := sum_lower (G.degree vs) vs k (fun _ hx => G.degree_of_connected distinct connected hx)
  rw [G.handshake] at h
  omega

private theorem sum_regular (f : V → Nat) (vs : List V) (k : Nat)
    (h : ∀ x ∈ vs, f x = k) : (vs.map f).sum = k * vs.length := by
  induction vs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ,
      ih (fun y hy => h y (by simp [hy])), h x (by simp), Nat.add_comm]

private theorem sum_near_regular (f : V → Nat) (vs : List V) (k : Nat) (v : V)
    (distinct : vs.Nodup) (usual : ∀ x ∈ vs, x ≠ v → f x = k) (exceptional : f v ≤ k + 1) :
    (vs.map f).sum ≤ k * vs.length + 1 := by
  induction vs with
  | nil => simp
  | cons x xs ih =>
    have dt := List.nodup_cons.mp distinct
    have ut := fun y hy => usual y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    by_cases e : x = v
    · subst x
      have eq := sum_regular f xs k (fun y hy => ut y hy (fun e => dt.1 (e ▸ hy)))
      omega
    · have := usual x (by simp) e
      have := ih dt.2 ut
      omega

theorem edgeCount_of_near_regular {vs : List V} {k : Nat} (distinct : vs.Nodup) (v : V)
    (minDegree : ∀ x ∈ vs, k ≤ G.degree vs x)
    (usual : ∀ x ∈ vs, x ≠ v → G.degree vs x = k)
    (exceptional : G.degree vs v ≤ k + 1) :
    G.edgeCount vs = (k * vs.length + 1) / 2 := by
  have lo := sum_lower _ _ _ minDegree
  have hi := sum_near_regular _ _ _ v distinct usual exceptional
  rw [G.handshake] at hi lo
  omega

end Graph
end ExtremalConnectivity
