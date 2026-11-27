import LeanProofs.Research.ButterflyRewiring.Fiber

namespace ButterflyRewiring

inductive LeftVertex | a | b | c | d deriving DecidableEq, Repr

def Kind.neighbors : Kind → List LeftVertex
  | .ab => [.a, .b]
  | .cd => [.c, .d]
  | .ac => [.a, .c]
  | .bd => [.b, .d]
  | .ad => [.a, .d]
  | .bc => [.b, .c]

abbrev Edge := LeftVertex × Nat

def HasEdge : List Kind → Edge → Prop
  | [], _ => False
  | x :: _, (r, 0) => r ∈ x.neighbors
  | _ :: xs, (r, n+1) => HasEdge xs (r, n)

private def lost (x y : Kind) : List LeftVertex :=
  x.neighbors.filter fun r => r ∉ y.neighbors

private def shift (e : Edge) : Edge := (e.1, e.2+1)

def edgeDifference : List Kind → List Kind → List Edge
  | x :: xs, y :: ys =>
    (lost x y).map (·, 0) ++ (edgeDifference xs ys).map shift
  | _, _ => []

theorem mem_edgeDifference {u v : List Kind} (len : u.length = v.length) (e : Edge) :
    e ∈ edgeDifference u v ↔ HasEdge u e ∧ ¬HasEdge v e := by
  induction u generalizing v e with
  | nil => simp [edgeDifference, HasEdge]
  | cons x xs ih =>
    cases v with
    | nil => simp at len
    | cons y ys =>
      obtain ⟨r, _ | n⟩ := e
      · simp [edgeDifference, HasEdge, lost, shift]
      · simpa [edgeDifference, HasEdge, shift] using ih (by simpa using len) (r,n)

theorem nodup_edgeDifference (u v : List Kind) : (edgeDifference u v).Nodup := by
  induction u generalizing v with
  | nil => simp [edgeDifference]
  | cons x xs ih =>
    cases v with
    | nil => simp [edgeDifference]
    | cons y ys =>
      apply List.nodup_append.mpr
      refine ⟨?_, ?_, ?_⟩
      · cases x <;> cases y <;> decide
      · rw [List.Nodup, List.pairwise_map]
        exact (ih ys).imp (fun {a b} ne h => ne (by simpa [shift, Prod.ext_iff] using h))
      · simp [shift]; grind

theorem length_edgeDifference (u v : List Kind) :
    (edgeDifference u v).length = removed u v := by
  induction u generalizing v with
  | nil => rfl
  | cons x xs ih =>
    cases v with
    | nil => rfl
    | cons y ys =>
      have h : (lost x y).length = x.cost y := by cases x <;> cases y <;> decide
      simp [edgeDifference, removed, ih, h]

private def rowDegree (w : List Kind) : LeftVertex → Nat
  | .a => w.count .ab + w.count .ac + w.count .ad
  | .b => w.count .ab + w.count .bd + w.count .bc
  | .c => w.count .cd + w.count .ac + w.count .bc
  | .d => w.count .cd + w.count .bd + w.count .ad

private theorem regular_row {w d} (h : Regular d w) (r : LeftVertex) : rowDegree w r = d := by
  cases r <;> simp_all [Regular, rowDegree]

private theorem row_cons (r : LeftVertex) (x : Kind) (w : List Kind) :
    rowDegree (x::w) r = rowDegree w r + (if r ∈ x.neighbors then 1 else 0) := by
  cases r <;> cases x <;> simp [rowDegree, Kind.neighbors] <;> omega

private theorem row_balance {u v : List Kind} (len : u.length = v.length) (r : LeftVertex) :
    ((edgeDifference u v).map Prod.fst).count r + rowDegree v r =
    ((edgeDifference v u).map Prod.fst).count r + rowDegree u r := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [edgeDifference]
  | cons x xs ih =>
    cases v with
    | nil => simp at len
    | cons y ys =>
      have h := ih (by simpa using len : xs.length = ys.length)
      have loc : (lost x y).count r + (if r ∈ y.neighbors then 1 else 0) =
          (lost y x).count r + (if r ∈ x.neighbors then 1 else 0) := by
        cases x <;> cases y <;> cases r <;> decide
      simp [edgeDifference, List.map_map, Function.comp_def, shift, row_cons]
      change ((edgeDifference xs ys).map (fun x => x.fst)).count r + rowDegree ys r =
        ((edgeDifference ys xs).map (fun x => x.fst)).count r + rowDegree xs r at h
      omega

private theorem col_balance (u v : List Kind) :
    ((edgeDifference u v).map Prod.snd).Perm ((edgeDifference v u).map Prod.snd) := by
  induction u generalizing v with
  | nil => cases v <;> exact .refl _
  | cons x xs ih =>
    cases v with
    | nil => exact .refl _
    | cons y ys =>
      have loc : (lost x y).map (fun _ => (0:Nat)) = (lost y x).map (fun _ => (0:Nat)) := by
        cases x <;> cases y <;> decide
      have h := (ih ys).map Nat.succ
      simp only [edgeDifference, List.map_append, List.map_map, Function.comp_def, shift] at h ⊢
      rw [loc]
      exact h.append_left _

private theorem lift_perm {α β : Type} (f : β → α) {xs : List α} {ys : List β}
    (h : xs.Perm (ys.map f)) : ∃ zs : List β, zs.Perm ys ∧ zs.map f = xs := by
  induction xs generalizing ys with
  | nil => have := h.length_eq; cases ys <;> simp_all
  | cons x xs ih =>
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (h.mem_iff.mp (List.mem_cons_self ..))
    obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp hy
    have move := @List.perm_middle _ y l r
    have tail := (h.trans (move.map f)).cons_inv
    obtain ⟨zs, hp, he⟩ := ih tail
    exact ⟨y::zs, (hp.cons y).trans move.symm, by simp [he]⟩

/-- Select distinct old edges in order. At each slot keep its left endpoint and
    use the right endpoint of the old edge at the indicated slot. -/
structure SwapWitness (q : Nat) (u v : List Kind) where
  old : List Edge
  fresh : List Edge
  old_perm : old.Perm (edgeDifference u v)
  fresh_perm : fresh.Perm (edgeDifference v u)
  size : old.length = q
  source : fresh.map Prod.fst = old.map Prod.fst
  slots : List (Fin old.length)
  permutes : slots.Perm (List.finRange old.length)
  targets : slots.map (fun i => old[i.val].2) = fresh.map Prod.snd
  deranges : ∀ (i : Nat) (hi : i < slots.length), slots[i].val ≠ i

private theorem list_of_slots {α : Type} (xs : List α) :
    (List.finRange xs.length).map (fun i => xs[i.val]) = xs := by
  apply List.ext_getElem <;> simp

theorem swapWitness_iff {q d : Nat} {u v : List Kind}
    (hu : Regular d u) (hv : Regular d v) (len : u.length = v.length) :
    Nonempty (SwapWitness q u v) ↔ removed u v = q := by
  constructor
  · rintro ⟨w⟩
    exact (length_edgeDifference u v).symm.trans (w.old_perm.length_eq.symm.trans w.size)
  · intro cost
    let old := edgeDifference u v
    let newEdges := edgeDifference v u
    have rows : (old.map Prod.fst).Perm (newEdges.map Prod.fst) := by
      apply List.perm_iff_count.mpr
      intro r
      have h := row_balance len r
      rw [regular_row hu, regular_row hv] at h
      exact Nat.add_right_cancel h
    obtain ⟨fresh, fp, rowsEq⟩ := lift_perm Prod.fst rows
    have cols := (fp.map Prod.snd).trans (col_balance v u)
    let getCol (i : Fin old.length) := old[i.val].2
    have order : (List.finRange old.length).map getCol = old.map Prod.snd := by
      simpa only [List.map_map, Function.comp_def, getCol] using
        congrArg (List.map Prod.snd) (list_of_slots old)
    obtain ⟨slots, permutes, targets⟩ := lift_perm getCol (xs := fresh.map Prod.snd) (ys := List.finRange old.length)
      (by rw [order]; exact cols)
    refine ⟨⟨old, fresh, .refl _, fp, (length_edgeDifference u v).trans cost,
      rowsEq, slots, permutes, targets, ?_⟩⟩
    intro i hi fixed
    have hiF : i < fresh.length := by
      have := congrArg List.length targets
      simp only [List.length_map] at this
      omega
    have hiO : i < old.length := by
      have := permutes.length_eq
      simp only [List.length_finRange] at this
      omega
    have r := congrArg (fun l : List LeftVertex => l[i]?) rowsEq
    have c := congrArg (fun l : List Nat => l[i]?) targets
    simp [hi, hiF, hiO, getCol, fixed] at r c
    have eq : fresh[i] = old[i] := Prod.ext r c.symm
    have hp := (mem_edgeDifference len.symm fresh[i]).mp (fp.mem_iff.mp (List.getElem_mem hiF))
    have oldMem := (mem_edgeDifference len old[i]).mp (List.getElem_mem hiO)
    exact hp.2 (eq ▸ oldMem.1)

end ButterflyRewiring
