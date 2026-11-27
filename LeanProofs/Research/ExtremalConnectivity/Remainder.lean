import LeanProofs.Research.ExtremalConnectivity.Graph

namespace ExtremalConnectivity

def sumGraph (L a : Nat) : Graph (Fin L) where
  adj x y := x ≠ y ∧ a ≤ (x.val + y.val) % L
  symm h := ⟨Ne.symm h.1, Nat.add_comm _ _ ▸ h.2⟩
  loopless _ h := h.1 rfl

@[simp] theorem sumGraph_adj {L a : Nat} {x y : Fin L} :
    (sumGraph L a).adj x y ↔ x ≠ y ∧ a ≤ (x.val + y.val) % L := Iff.rfl

theorem add_mod_fin {L : Nat} (x y : Fin L) :
    (x.val + y.val) % L =
      if x.val + y.val < L then x.val + y.val else x.val + y.val - L := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

def rowEntry {L a : Nat} (ha : a ≤ L) (x : Fin L) (i : Fin a) : Fin L :=
  ⟨if x.val ≤ i.val then i.val - x.val else L + i.val - x.val, by split <;> omega⟩

theorem rowEntry_iff {L a : Nat} (ha : a ≤ L) (x y : Fin L) (i : Fin a) :
    rowEntry ha x i = y ↔ i.val = (x.val + y.val) % L := by
  rw [Fin.ext_iff, add_mod_fin]
  simp only [rowEntry]
  split <;> split <;> omega

def intervalRow {L a : Nat} (ha : a ≤ L) (x : Fin L) : List (Fin L) :=
  (List.finRange a).map (rowEntry ha x)

@[simp] theorem intervalRow_length {L a : Nat} (ha : a ≤ L) (x : Fin L) :
    (intervalRow ha x).length = a := by simp [intervalRow]

theorem intervalRow_nodup {L a : Nat} (ha : a ≤ L) (x : Fin L) :
    (intervalRow ha x).Nodup := by
  apply List.Pairwise.map _ _ (List.nodup_finRange a)
  intro i j hij eq
  apply hij
  apply Fin.ext
  exact ((rowEntry_iff ha x _ i).mp eq).trans ((rowEntry_iff ha x _ j).mp rfl).symm

@[simp] theorem mem_intervalRow {L a : Nat} (ha : a ≤ L) (x y : Fin L) :
    y ∈ intervalRow ha x ↔ (x.val + y.val) % L < a := by
  simp only [intervalRow, List.mem_map, List.mem_finRange, true_and, rowEntry_iff]
  constructor
  · rintro ⟨i, e⟩; omega
  · exact fun h => ⟨⟨_, h⟩, rfl⟩

def sumOmit {L a : Nat} (ha : a ≤ L) (i : Fin a) : Fin L :=
  ⟨if i.val < (a+1)/2 then i.val else (L+1)/2 + i.val - (a+1)/2,
   by split <;> omega⟩

theorem sumOmit_injective {L a : Nat} (ha : a ≤ L) {i j : Fin a}
    (e : sumOmit ha i = sumOmit ha j) : i = j := by
  apply Fin.ext
  have eq := congrArg Fin.val e
  simp only [sumOmit] at eq
  split at eq <;> split at eq <;> omega

theorem sumOmit_adj_two {L : Nat} (hL : 4 ≤ L) (ha : 2 ≤ L) {i j : Fin 2} (hne : i ≠ j) :
    (sumGraph L 2).adj (sumOmit ha i) (sumOmit ha j) := by
  refine ⟨fun e => hne (sumOmit_injective _ e), ?_⟩
  have hij : i.val ≠ j.val := fun e => hne (Fin.ext e)
  rw [add_mod_fin]
  simp only [sumOmit]
  split <;> split <;> split <;> omega

private theorem omit_image {L a : Nat} (ha : a ≤ L) (x : Fin L) :
    (∃ i, sumOmit ha i = x) ↔
    x.val < (a+1)/2 ∨ ((L+1)/2 ≤ x.val ∧ x.val < (L+1)/2 + a/2) := by
  constructor
  · rintro ⟨i, rfl⟩
    simp only [sumOmit]
    split <;> omega
  · rintro (low | high)
    · exact ⟨⟨x.val, by omega⟩, Fin.ext (by simp [sumOmit, low])⟩
    · let i : Fin a := ⟨x.val - (L+1)/2 + (a+1)/2, by omega⟩
      refine ⟨i, Fin.ext ?_⟩
      simp only [sumOmit, i]
      split <;> omega

private theorem degree_partition {L a : Nat} (x : Fin L) (vs : List (Fin L)) :
    (sumGraph L a).degree vs x +
      (vs.filter fun y => decide ((x.val + y.val) % L < a)).length +
      (if (x.val + x.val) % L < a then 0 else vs.count x) = vs.length := by
  classical
  induction vs with
  | nil => simp
  | cons y ys ih =>
    by_cases eq : y = x
    · subst y
      by_cases hit : (x.val + x.val) % L < a <;>
        simp [Graph.degree_cons, sumGraph_adj, hit] at * <;> omega
    · by_cases hit : (x.val + y.val) % L < a
      · have h := Nat.not_le_of_gt hit
        simp [Graph.degree_cons, sumGraph_adj, hit, h, eq] at *
        omega
      · have h := Nat.le_of_not_gt hit
        simp [Graph.degree_cons, sumGraph_adj, hit, h, eq, Ne.symm eq] at *
        omega

theorem sumGraph_degree {L a : Nat} (ha : a ≤ L) (x : Fin L) :
    (sumGraph L a).degree (List.finRange L) x + a +
      (if (x.val + x.val) % L < a then 0 else 1) = L := by
  have p := degree_partition (a := a) x (List.finRange L)
  have cnt := (List.nodup_finRange L).count (a := x)
  simp only [List.mem_finRange, ↓reduceIte] at cnt
  rw [cnt, List.length_finRange] at p
  have eq := (List.perm_ext_iff_of_nodup
    ((List.nodup_finRange L).filter (fun y => decide ((x.val + y.val) % L < a)))
    (intervalRow_nodup ha x)).mpr (by intro y; simp)
  rwa [eq.length_eq, intervalRow_length] at p

theorem sumGraph_degree_exact {L a : Nat} (ha : a ≤ L) (pos : 0 < a) (x : Fin L) :
    (sumGraph L a).degree (List.finRange L) x +
      (a - @ite _ (∃ i, sumOmit ha i = x) (Classical.propDecidable _) 1 0) =
      if L % 2 = 0 ∧ a % 2 = 1 ∧ x.val = (L+1)/2 + a/2 then L else L - 1 := by
  classical
  have deg := sumGraph_degree ha x
  rw [add_mod_fin] at deg
  rw [omit_image]
  split at deg <;> split at deg <;> split <;> split <;> omega

theorem sumGraph_profile {L a : Nat} (ha : a ≤ L) (pos : 0 < a) :
    ∃ e : Fin L, ∀ x : Fin L,
      let t := (sumGraph L a).degree (List.finRange L) x +
        (a - @ite _ (∃ i, sumOmit ha i = x) (Classical.propDecidable _) 1 0)
      L - 1 ≤ t ∧ t ≤ L ∧ (x ≠ e → t = L - 1) := by
  let e : Fin L := ⟨((L+1)/2 + a/2) % L, Nat.mod_lt _ (by omega)⟩
  refine ⟨e, fun x => ?_⟩
  dsimp only
  rw [sumGraph_degree_exact ha pos]
  split
  · next hit =>
      have eq : x = e := Fin.ext (by
        change x.val = ((L+1)/2 + a/2) % L
        rw [← hit.2.2, Nat.mod_eq_of_lt x.isLt])
      omega
  · omega

end ExtremalConnectivity
