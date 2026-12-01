import LeanProofs.Research.CausalFiniteInverse.Residues

namespace LeanProofs.Research.CausalFiniteInverse

open BoundedRunCompression

namespace SixCycle

def graph : TransferGraph 8 6 where
  ends e := (e + 2, if e = 5 then 2 else e + 3)
  bounded e he := by
    dsimp
    split <;> omega

def seed (e : Nat) : Int := ([-5, -5, -2, 2, 5, 5] : List Int)[e]?.getD 0

def residual (k : Nat) : Int := ([10, -20, 7, 2, 2, 2, -3, 0] : List Int)[k]?.getD 0

private theorem seed_inverse : graph.balance seed = inverse residual := by
  apply inverse_unique
  · decide
  · decide
  · intro k
    by_cases hk : k < 8
    · have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases h with _ | _ | _ | _ | _ | _ | _ | _ <;> subst k <;> decide
    · have hr : residual k = 0 := by
        unfold residual
        rw [List.getElem?_eq_none (by simpa using hk)]
        rfl
      rw [graph.balance_tail seed k (by omega), graph.balance_tail seed (k+1) (by omega),
        graph.balance_tail seed (k+2) (by omega), hr]
      decide

private theorem only_shift (f : Nat → Int) (hf : graph.balance f = graph.balance seed) :
    ∃ t : Int, ∀ e < 6, f e = seed e + t := by
  refine ⟨f 0 - seed 0, ?_⟩
  have h3 := congrFun hf 3
  have h4 := congrFun hf 4
  have h5 := congrFun hf 5
  have h6 := congrFun hf 6
  have h7 := congrFun hf 7
  simp [graph, TransferGraph.balance, partialSum, TransferGraph.column, seed] at h3 h4 h5 h6 h7
  intro e he
  have h : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 := by omega
  rcases h with _ | _ | _ | _ | _ | _ <;> subst e <;> simp [seed] <;> omega

private theorem shift_cost (f : Nat → Int) {t : Int}
    (hf : ∀ e < 6, f e = seed e + t) :
    transferCost 5 f 6 = transferCost 5 (fun e => seed e + t) 6 := by
  have h (j : Nat) (hj : j ≤ 6) :
      transferCost 5 f j = transferCost 5 (fun e => seed e + t) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [transferCost, vectorNeed] at ih ⊢
      rw [ih (by omega), hf j (by omega)]
  exact h 6 (by decide)

private theorem zero_forces_shift (f : Nat → Int) {t : Int} (hf : ∀ e < 6, f e = seed e + t)
    (hz : ∃ e < 6, f e = 0) : t = 5 ∨ t = 2 ∨ t = -2 ∨ t = -5 := by
  obtain ⟨e, he, hz⟩ := hz
  have hh := hf e he
  have h : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 := by omega
  rcases h with _ | _ | _ | _ | _ | _ <;> subst e <;> simp [seed, hz] at hh <;> omega

theorem unused_edge_cost (f : Nat → Int) (hf : graph.balance f = inverse residual)
    (hz : ∃ e < 6, f e = 0) : transferCost 5 f 6 = 7 := by
  rw [← seed_inverse] at hf
  obtain ⟨t, ht⟩ := only_shift f hf
  rw [shift_cost f ht]
  rcases zero_forces_shift f ht hz with _ | _ | _ | _ <;> subst t <;> decide

theorem exact_cost :
    (∃ f, graph.balance f = inverse residual ∧ transferCost 5 f 6 = 6) ∧
      ∀ f, graph.balance f = inverse residual → 6 ≤ transferCost 5 f 6 := by
  refine ⟨⟨seed, seed_inverse, by decide⟩, ?_⟩
  intro f hf
  by_cases hz : ∃ e < 6, f e = 0
  · rw [unused_edge_cost f hf hz]
    decide
  · have pos (e : Nat) (he : e < 6) : 1 ≤ ceilRuns (f e).natAbs 5 := by
      have hn : f e ≠ 0 := fun h => hz ⟨e, he, h⟩
      unfold ceilRuns
      omega
    have h (j : Nat) (hj : j ≤ 6) : j ≤ transferCost 5 f j := by
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        have h' := Nat.add_le_add (ih (by omega)) (pos j (by omega))
        exact h'
    exact h 6 (by decide)

theorem exact_budget (B : Nat) :
    (∃ s : Schedule, Valid s (fun _ => 5) 6 ∧ s.length ≤ B ∧
      graph.balance (extract s) = inverse residual) ↔ 6 ≤ B := by
  rw [transfer_schedule_iff graph 5 B (by decide)]
  constructor
  · rintro ⟨f, hf, hB⟩
    exact Nat.le_trans (exact_cost.2 f hf) hB
  · intro hB
    obtain ⟨f, hf, hcost⟩ := exact_cost.1
    exact ⟨f, hf, by simpa only [hcost] using hB⟩

end SixCycle
end LeanProofs.Research.CausalFiniteInverse
