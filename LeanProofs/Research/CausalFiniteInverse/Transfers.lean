import LeanProofs.Research.CausalFiniteInverse.Schedule

namespace LeanProofs.Research.CausalFiniteInverse

open BoundedRunCompression

structure TransferGraph (n m : Nat) where
  ends : Nat → Nat × Nat
  bounded : ∀ e < m, (ends e).1 < n ∧ (ends e).2 < n

def TransferGraph.column (G : TransferGraph n m) (e v : Nat) : Int :=
  (if (G.ends e).2 = v then 1 else 0) - (if (G.ends e).1 = v then 1 else 0)

def TransferGraph.balance (G : TransferGraph n m) (f : Nat → Int) (v : Nat) : Int :=
  partialSum (fun e => G.column e v * f e) m

theorem TransferGraph.balance_congr (G : TransferGraph n m) {f g : Nat → Int}
    (h : ∀ e < m, f e = g e) : G.balance f = G.balance g := by
  funext v
  unfold TransferGraph.balance
  have go (j : Nat) (hj : j ≤ m) :
      partialSum (fun e => G.column e v * f e) j =
        partialSum (fun e => G.column e v * g e) j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [partialSum, partialSum, ih (by omega), h j (by omega)]
  exact go m (Nat.le_refl _)

theorem TransferGraph.balance_tail (G : TransferGraph n m) (f : Nat → Int)
    (v : Nat) (hv : n ≤ v) : G.balance f v = 0 := by
  have go (j : Nat) (hj : j ≤ m) : partialSum (fun e => G.column e v * f e) j = 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have ⟨ha, hb⟩ := G.bounded j (by omega)
      rw [partialSum, ih (by omega)]
      simp [TransferGraph.column, show (G.ends j).1 ≠ v by omega,
        show (G.ends j).2 ≠ v by omega]
  exact go m (Nat.le_refl _)

theorem TransferGraph.balance_add_scaled (G : TransferGraph n m) (f g : Nat → Int) (a : Int)
    (v : Nat) : G.balance (fun e => f e + a * g e) v = G.balance f v + a * G.balance g v := by
  unfold TransferGraph.balance
  have h (j : Nat) : partialSum (fun e => G.column e v * (f e + a * g e)) j =
      partialSum (fun e => G.column e v * f e) j +
      a * partialSum (fun e => G.column e v * g e) j := by
    induction j with
    | zero => simp [partialSum]
    | succ j ih =>
      rw [partialSum, ih, partialSum, partialSum]
      simp only [Int.mul_add, ← Int.mul_assoc]
      rw [Int.mul_comm (G.column j v) a]
      omega
  exact h m

def transferCost (q : Nat) (f : Nat → Int) (m : Nat) : Nat := vectorNeed f (fun _ => q) m

theorem transferCost_mono {q m : Nat} {f g : Nat → Int}
    (h : ∀ e < m, ceilRuns (f e).natAbs q ≤ ceilRuns (g e).natAbs q) :
    transferCost q f m ≤ transferCost q g m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    exact Nat.add_le_add (ih (fun e he => h e (by omega))) (h m (Nat.lt_succ_self _))

theorem transfer_schedule_iff (G : TransferGraph n m) (q B : Nat) (hq : 0 < q)
    (x : Nat → Int) :
    (∃ s : Schedule, Valid s (fun _ => q) m ∧ s.length ≤ B ∧ G.balance (extract s) = x) ↔
      ∃ f, G.balance f = x ∧ transferCost q f m ≤ B := by
  constructor
  · rintro ⟨s, hv, hB, hx⟩
    exact ⟨extract s, hx, Nat.le_trans (vector_lower_bound _ _ _ (fun _ _ => hq) hv) hB⟩
  · rintro ⟨f, hx, hB⟩
    refine ⟨grouped f (fun _ => q) m, grouped_valid _ _ _ (fun _ _ => hq), ?_, ?_⟩
    · simpa [grouped_length _ _ _ (fun _ _ => hq), transferCost] using hB
    · rw [G.balance_congr (g := f) (fun e he => by simp [extract_grouped, he]), hx]

theorem transfer_inverse_budget_iff (G : TransferGraph n m) (q B : Nat) (hq : 0 < q)
    (r : Nat → Int) (hr : ∀ k, n ≤ k → r k = 0) :
    (∃ s : Schedule, Valid s (fun _ => q) m ∧ s.length ≤ B ∧
      let x := G.balance (extract s)
      x 0 = 0 ∧ x 1 = 0 ∧ ∀ k, x (k+2) - 2 * x (k+1) + x k = r k) ↔
    partialSum r n = 0 ∧ moment r n = 0 ∧
      ∃ f, G.balance f = inverse r ∧ transferCost q f m ≤ B := by
  constructor
  · rintro ⟨s, hv, hB, h0, h1, hd⟩
    have hx := inverse_unique r (G.balance (extract s)) h0 h1 hd
    have hm := (finite_support_iff r n hr).mp (hx ▸ G.balance_tail (extract s))
    exact ⟨hm.1, hm.2, (transfer_schedule_iff G q B hq _).mp ⟨s, hv, hB, hx⟩⟩
  · rintro ⟨_, _, hf⟩
    obtain ⟨s, hv, hB, hx⟩ := (transfer_schedule_iff G q B hq _).mpr hf
    refine ⟨s, hv, hB, ?_⟩
    dsimp only
    rw [hx]
    exact ⟨inverse_zero r, inverse_one r, inverse_difference r⟩

end LeanProofs.Research.CausalFiniteInverse
