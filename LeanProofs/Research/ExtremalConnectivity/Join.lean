import LeanProofs.Research.ExtremalConnectivity.Graph

namespace ExtremalConnectivity

variable {a L : Nat}

def joinGraph (R : Graph (Fin L)) (miss : Fin a → Fin L) : Graph (Fin a ⊕ Fin L) where
  adj
    | .inl _, .inl _ => False
    | .inl s, .inr r | .inr r, .inl s => miss s ≠ r
    | .inr r, .inr t => R.adj r t
  symm := by intro x y; cases x <;> cases y <;> first | exact id | exact R.symm
  loopless := by intro x; cases x <;> first | exact id | exact R.loopless _

def joinVertices (a L : Nat) : List (Fin a ⊕ Fin L) :=
  (List.finRange a).map Sum.inl ++ (List.finRange L).map Sum.inr

@[simp] theorem joinVertices_length (a L : Nat) : (joinVertices a L).length = a + L := by
  simp [joinVertices]

theorem joinVertices_nodup (a L : Nat) : (joinVertices a L).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨List.Pairwise.map _ (fun _ _ h e => h (Sum.inl.inj e)) (List.nodup_finRange _),
    List.Pairwise.map _ (fun _ _ h e => h (Sum.inr.inj e)) (List.nodup_finRange _), ?_⟩
  simp [List.mem_map]

@[simp] theorem mem_joinVertices (x : Fin a ⊕ Fin L) : x ∈ joinVertices a L := by
  cases x <;> simp [joinVertices, List.mem_finRange]

private theorem count_complement {T : Type} [DecidableEq T] (vs : List T) (v : T)
    (hn : vs.Nodup) :
    vs.countP (fun x => decide (x ≠ v)) = vs.length - (if v ∈ vs then 1 else 0) := by
  have h := List.length_eq_countP_add_countP (fun (x : T) => x == v) (l := vs)
  rw [← List.count_eq_countP, hn.count] at h
  have he : vs.countP (fun a => decide (¬ ((a == v) = true))) =
      vs.countP (fun x => decide (x ≠ v)) := List.countP_congr (by simp)
  rw [he] at h
  omega

theorem join_degree_left (R : Graph (Fin L)) (miss : Fin a → Fin L) (s : Fin a) :
    (joinGraph R miss).degree (joinVertices a L) (.inl s) = L - 1 := by
  classical
  simp only [Graph.degree, ← List.countP_eq_length_filter, joinVertices,
    List.countP_append, List.countP_map]
  calc
    _ = (List.finRange a).countP (fun _ => false) +
        (List.finRange L).countP (fun r => decide (r ≠ miss s)) := by
      congr 1 <;> apply List.countP_congr <;> simp [joinGraph, ne_comm]
    _ = _ := by rw [count_complement _ _ (List.nodup_finRange _)]; simp [List.mem_finRange, Function.const]

theorem join_degree_right (R : Graph (Fin L)) (miss : Fin a → Fin L)
    (inj : Function.Injective miss) (r : Fin L) :
    (joinGraph R miss).degree (joinVertices a L) (.inr r) =
      R.degree (List.finRange L) r +
        (a - @ite _ (∃ s, miss s = r) (Classical.propDecidable _) 1 0) := by
  classical
  simp only [Graph.degree, ← List.countP_eq_length_filter, joinVertices,
    List.countP_append, List.countP_map]
  have h := count_complement ((List.finRange a).map miss) r
    (List.Pairwise.map miss (fun _ _ h e => h (inj e)) (List.nodup_finRange _))
  rw [List.countP_map] at h
  change (List.finRange a).countP (fun s => decide (miss s ≠ r)) = _ at h
  calc
    _ = (List.finRange a).countP (fun s => decide (miss s ≠ r)) +
        (List.finRange L).countP (fun t => decide (R.adj r t)) := by
      congr 1 <;> apply List.countP_congr <;> simp only [Function.comp_apply, decide_eq_true_eq] <;> intros <;> rfl
    _ = _ := by rw [h]; simp [List.mem_map, List.mem_finRange, Nat.add_comm]; split <;> simp_all

private def leftPart {S T : Type} : List (S ⊕ T) → List S
  | [] => []
  | .inl s :: xs => s :: leftPart xs
  | .inr _ :: xs => leftPart xs

private def rightPart {S T : Type} : List (S ⊕ T) → List T
  | [] => []
  | .inl _ :: xs => rightPart xs
  | .inr r :: xs => r :: rightPart xs

@[local simp] private theorem mem_left {S T : Type} {s : S} {xs : List (S ⊕ T)} :
    s ∈ leftPart xs ↔ Sum.inl s ∈ xs := by
  induction xs with
  | nil => simp [leftPart]
  | cons x xs ih => cases x <;> simp [leftPart, ih]

@[local simp] private theorem mem_right {S T : Type} {r : T} {xs : List (S ⊕ T)} :
    r ∈ rightPart xs ↔ Sum.inr r ∈ xs := by
  induction xs with
  | nil => simp [rightPart]
  | cons x xs ih => cases x <;> simp [rightPart, ih]

private theorem parts_nodup {S T : Type} {xs : List (S ⊕ T)} (hn : xs.Nodup) :
    (leftPart xs).Nodup ∧ (rightPart xs).Nodup := by
  induction xs with
  | nil => simp [leftPart, rightPart]
  | cons x xs ih =>
    have ⟨l,r⟩ := ih (List.nodup_cons.mp hn).2
    have h := (List.nodup_cons.mp hn).1
    cases x <;> simp [leftPart, rightPart, h, l, r]

private theorem length_parts {S T : Type} (xs : List (S ⊕ T)) :
    xs.length = (leftPart xs).length + (rightPart xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [leftPart, rightPart, ih] <;> omega

private theorem fin_length {n : Nat} {xs : List (Fin n)} (hn : xs.Nodup) : xs.length ≤ n := by
  simpa using hn.length_le_of_subset (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)

private theorem cross_bounds {S T : Type} {f : S → T} (inj : Function.Injective f)
    {xs : List S} {ys : List T} (nx : xs.Nodup) (ny : ys.Nodup)
    (h : ∀ s ∈ xs, ∀ r ∈ ys, f s = r) :
    (0 < xs.length → ys.length ≤ 1) ∧ (0 < ys.length → xs.length ≤ 1) := by
  constructor
  · intro hp
    obtain ⟨s,hs⟩ := List.length_pos_iff_exists_mem.mp hp
    exact ny.length_le_of_subset (l₂ := [f s]) (fun r hr => by simp [(h s hs r hr).symm])
  · intro hp
    obtain ⟨r,hr⟩ := List.length_pos_iff_exists_mem.mp hp
    cases xs with
    | nil => simp
    | cons s xs =>
      apply nx.length_le_of_subset (l₂ := [s])
      intro t ht
      exact List.mem_singleton.mpr (inj ((h t ht r hr).trans (h s (by simp) r hr).symm))

theorem join_independence (R : Graph (Fin L)) (miss : Fin a → Fin L)
    (inj : Function.Injective miss) (ha : 2 ≤ a)
    (bound : ∀ A, R.Independent A → A.length ≤ a) :
    (joinGraph R miss).IndependenceNumber a := by
  constructor
  · refine ⟨(List.finRange a).map Sum.inl, ⟨?_, ?_⟩, by simp⟩
    · exact List.Pairwise.map _ (fun _ _ h e => h (Sum.inl.inj e)) (List.nodup_finRange _)
    · intro x hx y hy
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact fun _ => id
  · intro A hA
    have ⟨nl,nr⟩ := parts_nodup hA.1
    have cross := cross_bounds inj nl nr (fun s hs r hr =>
      Classical.byContradiction (hA.2 (.inl s) (mem_left.mp hs) (.inr r) (mem_right.mp hr)
        (by simp)))
    have rb := bound (rightPart A) ⟨nr, fun x hx y hy hxy =>
      hA.2 (.inr x) (mem_right.mp hx) (.inr y) (mem_right.mp hy)
        (fun e => hxy (Sum.inr.inj e))⟩
    have lb := fin_length nl
    have := length_parts A
    omega

theorem join_connected {k : Nat} (R : Graph (Fin (k+1))) (miss : Fin a → Fin (k+1))
    (inj : Function.Injective miss) (ha : 2 ≤ a)
    (two : a = 2 → ∀ s t, s ≠ t → R.adj (miss s) (miss t))
    (rc : R.KConnected (k+1) (k-a))
    (md : ∀ x, k ≤ (joinGraph R miss).degree (joinVertices a (k+1)) x) :
    (joinGraph R miss).KConnected (k+a+1) k := by
  refine ⟨by omega, ?_⟩
  intro A B na nb ea eb dis anti
  let G := joinGraph R miss
  have back : ∀ y ∈ B, ∀ x ∈ A, ¬ G.adj y x :=
    fun y hy x hx h => anti x hx y hy (G.symm h)
  have dis' : ∀ y ∈ B, y ∉ A := fun y hy hx => dis y hx hy
  have singleton {X Y : List (Fin a ⊕ Fin (k+1))} (dY : Y.Nodup)
      (sep : ∀ x ∈ X, x ∉ Y) (ant : ∀ x ∈ X, ∀ y ∈ Y, ¬ G.adj x y)
      (one : X.length = 1) : X.length + Y.length ≤ k+a+1-k := by
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp one
    have h := G.singleton_cut_bound mem_joinVertices (joinVertices_nodup a (k+1)) dY
      (sep x (by simp)) (ant x (by simp))
    rw [joinVertices_length] at h
    have m := md x
    change k ≤ G.degree _ _ at m
    simp; omega
  by_cases oneA : A.length = 1
  · exact singleton nb dis anti oneA
  by_cases oneB : B.length = 1
  · simpa only [Nat.add_comm B.length A.length] using singleton na dis' back oneB
  have pA : 0 < A.length := List.length_pos_iff_exists_mem.mpr (A.exists_mem_of_ne_nil ea)
  have pB : 0 < B.length := List.length_pos_iff_exists_mem.mpr (B.exists_mem_of_ne_nil eb)
  have ⟨la,ra⟩ := parts_nodup na
  have ⟨lb,rb⟩ := parts_nodup nb
  have lenA := length_parts A
  have lenB := length_parts B
  have bothLeft : (leftPart A ++ leftPart B).Nodup := List.nodup_append.mpr
    ⟨la, lb, fun s hs t ht e => dis (.inl s) (mem_left.mp hs) (e ▸ mem_left.mp ht)⟩
  have cap := fin_length bothLeft
  rw [List.length_append] at cap
  have ab : ∀ s ∈ leftPart A, ∀ r ∈ rightPart B, miss s = r :=
    fun s hs r hr => Classical.byContradiction (anti (.inl s) (mem_left.mp hs) (.inr r) (mem_right.mp hr))
  have ba : ∀ s ∈ leftPart B, ∀ r ∈ rightPart A, miss s = r :=
    fun s hs r hr => Classical.byContradiction (back (.inl s) (mem_left.mp hs) (.inr r) (mem_right.mp hr))
  have ⟨abR,abL⟩ := cross_bounds inj la rb ab
  have ⟨baR,baL⟩ := cross_bounds inj lb ra ba
  by_cases noS : (leftPart A).length + (leftPart B).length = 0
  · have nzA : rightPart A ≠ [] := fun e => by simp [e] at lenA; omega
    have nzB : rightPart B ≠ [] := fun e => by simp [e] at lenB; omega
    have bound := rc.2 (rightPart A) (rightPart B) ra rb nzA nzB
      (fun r hr rB => dis (.inr r) (mem_right.mp hr) (mem_right.mp rB))
      (fun r hr t ht => anti (.inr r) (mem_right.mp hr) (.inr t) (mem_right.mp ht))
    omega
  by_cases small : (rightPart A).length + (rightPart B).length ≤ 1
  · omega
  have posLA : 0 < (leftPart A).length := by omega
  have posLB : 0 < (leftPart B).length := by omega
  have posRA : 0 < (rightPart A).length := by omega
  have posRB : 0 < (rightPart B).length := by omega
  by_cases a2 : a = 2
  · obtain ⟨s,hs⟩ := List.length_pos_iff_exists_mem.mp posLA
    obtain ⟨t,ht⟩ := List.length_pos_iff_exists_mem.mp posLB
    obtain ⟨r,hr⟩ := List.length_pos_iff_exists_mem.mp posRA
    obtain ⟨q,hq⟩ := List.length_pos_iff_exists_mem.mp posRB
    have ne : t ≠ s := fun e => dis (.inl s) (mem_left.mp hs) (e ▸ mem_left.mp ht)
    have edge := two a2 t s ne
    rw [ba t ht r hr, ab s hs q hq] at edge
    exact False.elim (anti (.inr r) (mem_right.mp hr) (.inr q) (mem_right.mp hq) edge)
  · omega

theorem join_extremal {k : Nat} (R : Graph (Fin (k+1))) (miss : Fin a → Fin (k+1))
    (inj : Function.Injective miss) (ha : 2 ≤ a)
    (two : a = 2 → ∀ s t, s ≠ t → R.adj (miss s) (miss t))
    (rc : R.KConnected (k+1) (k-a)) (rb : ∀ A, R.Independent A → A.length ≤ a)
    (profile : ∃ e : Fin (k+1), ∀ r : Fin (k+1),
      let t := R.degree (List.finRange (k+1)) r +
        (a - @ite _ (∃ s, miss s = r) (Classical.propDecidable _) 1 0)
      k ≤ t ∧ t ≤ k+1 ∧ (r ≠ e → t = k)) :
    let G := joinGraph R miss
    let vs := joinVertices a (k+1)
    G.KConnected (k+a+1) k ∧ G.IndependenceNumber a ∧ (∀ x, k ≤ G.degree vs x) ∧
      G.edgeCount vs = (k*(k+a+1)+1)/2 := by
  dsimp only
  obtain ⟨e,h⟩ := profile
  have left (s : Fin a) : (joinGraph R miss).degree (joinVertices a (k+1)) (.inl s) = k := by
    simp [join_degree_left]
  have md : ∀ x, k ≤ (joinGraph R miss).degree (joinVertices a (k+1)) x := by
    intro x
    cases x with
    | inl s => exact Nat.le_of_eq (left s).symm
    | inr r => rw [join_degree_right _ _ inj]; exact (h r).1
  refine ⟨join_connected R miss inj ha two rc md, join_independence R miss inj ha rb, md, ?_⟩
  have near := (joinGraph R miss).edgeCount_of_near_regular (joinVertices_nodup a (k+1))
    (.inr e) (fun x _ => md x) (fun x _ ne => ?_) ?_
  · simpa only [joinVertices_length, show a+(k+1) = k+a+1 by omega] using near
  · cases x with
    | inl s => exact left s
    | inr r =>
      rw [join_degree_right _ _ inj]
      exact (h r).2.2 (fun eq => ne (congrArg Sum.inr eq))
  · rw [join_degree_right _ _ inj]
    exact (h e).2.1

end ExtremalConnectivity
