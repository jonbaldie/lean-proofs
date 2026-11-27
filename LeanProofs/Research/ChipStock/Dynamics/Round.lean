import LeanProofs.Research.ChipStock.Dynamics.Model

namespace LeanProofs.Research.ChipFiringStar.Star

open LeanProofs.Research.NetworkLeastAction

private theorem fire_leaves (A : Star d) (leaves : List (Fin d)) (distinct : leaves.Nodup)
    (s : Stock (Vertex d)) (ready : ∀ i ∈ leaves, A.active (some i) (s (some i))) :
    Legal A.effect A.active s (leaves.map some) ∧
    ∀ i, run A.effect s (leaves.map some) (some i) =
      s (some i) - (if i ∈ leaves then (A.period i : Int) else 0) := by
  induction leaves generalizing s with
  | nil => simp [Legal, run]
  | cons a tail ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp distinct
    have nextReady (i : Fin d) (hi : i ∈ tail) :
        A.active (some i) (fire A.effect s (some a) (some i)) := by
      have ne : a ≠ i := fun h => ha (h ▸ hi)
      simpa [fire, effect, ne] using ready i (List.mem_cons_of_mem _ hi)
    obtain ⟨legal, final⟩ := ih ht _ nextReady
    refine ⟨⟨ready a (by simp), legal⟩, ?_⟩
    intro i
    change run A.effect (fire A.effect s (some a)) (tail.map some) (some i) = _
    rw [final]
    by_cases he : a = i
    · subst i
      simp [fire, effect, ha, Int.sub_eq_add_neg]
    · simp [fire, effect, he, Ne.symm he]

private theorem residue_succ (A : Star d) (t : Nat) (i : Fin d) :
    A.residue (t+1) i = if A.residue t i + 1 = A.period i then 0 else A.residue t i + 1 := by
  have hlt := A.residue_lt t i
  have step : A.residue (t+1) i = (A.residue t i + 1) % A.period i := by
    simp [residue, ← Nat.add_assoc, Nat.mod_add_mod]
  rw [step]
  split
  · rename_i h
    simp [h]
  · apply Nat.mod_eq_of_lt
    omega

/-- A legal hub firing followed by the leaves that reach their firing thresholds. -/
theorem legal_round (A : Star d) (total : Int) (t : Nat)
    (h : A.active none (A.drained total t none)) :
    ∃ w : List (Vertex d), Legal A.effect A.active (A.drained total t) w ∧
      run A.effect (A.drained total t) w = A.drained total (t+1) ∧ w.count none = 1 := by
  let wraps := fun i => decide (A.residue t i + 1 = A.period i)
  let leaves := (List.finRange d).filter wraps
  have mem (i : Fin d) : i ∈ leaves ↔ A.residue t i + 1 = A.period i := by
    simp [leaves, wraps, List.mem_finRange]
  let s := fire A.effect (A.drained total t) none
  have afterHub (i : Fin d) : s (some i) = (A.residue t i : Int) + 1 := rfl
  have ready (i : Fin d) (hi : i ∈ leaves) : A.active (some i) (s (some i)) := by
    have eq := (mem i).mp hi
    change (A.period i : Int) ≤ s (some i)
    rw [afterHub]
    omega
  have distinct : leaves.Nodup := (List.nodup_finRange d).filter _
  obtain ⟨legal, final⟩ := fire_leaves A leaves distinct s ready
  refine ⟨none :: leaves.map some, ⟨h, legal⟩, ?_, ?_⟩
  · apply A.run_eq_drained
    intro i
    change run A.effect s (leaves.map some) (some i) = _
    rw [final, afterHub, residue_succ]
    by_cases hi : i ∈ leaves
    · have eq := (mem i).mp hi
      simp only [ite_eq_left hi, ite_eq_left eq]
      omega
    · have ne := mt (mem i).mpr hi
      simp [hi, ne]
  · have absent : (none : Vertex d) ∉ leaves.map some := by simp
    simp [List.count_eq_zero.mpr absent]

end LeanProofs.Research.ChipFiringStar.Star
