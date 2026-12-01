import LeanProofs.Research.CausalFiniteInverse.Forest

namespace LeanProofs.Research.CausalFiniteInverse

open BoundedRunCompression

private theorem ceil_box (q b : Nat) (hq : 0 < q) (x : Int) :
    ceilRuns x.natAbs q ≤ b ↔ -(q : Int) * b ≤ x ∧ x ≤ (q : Int) * b := by
  have hn : ceilRuns x.natAbs q ≤ b ↔ x.natAbs ≤ q * b := by
    constructor
    · intro h
      unfold ceilRuns at h
      have h' := (Nat.div_le_iff_le_mul hq).mp h
      rw [Nat.mul_comm b q] at h'
      omega
    · intro h
      exact ceilRuns_le_of_le_mul hq (by rwa [Nat.mul_comm])
  rw [hn, Int.neg_mul]
  have hl := Int.le_natAbs (a := -x)
  rw [Int.natAbs_neg] at hl
  have hh := Int.le_natAbs (a := x)
  have hc : x.natAbs ≤ q * b ↔ (x.natAbs : Int) ≤ (q : Int) * b := by
    exact_mod_cast Iff.rfl
  rw [hc]
  constructor
  · omega
  · intro h
    by_cases hs : 0 ≤ x
    · rw [Int.natAbs_of_nonneg hs]
      exact h.2
    · have hs' : 0 ≤ -x := by omega
      rw [← Int.natAbs_neg, Int.natAbs_of_nonneg hs']
      omega

def residueFlag (r : Int) : Nat := if r = 0 then 0 else 1

theorem residue_edge_budget (q b : Nat) (hq : 0 < q) (r k : Int)
    (hr : 0 ≤ r ∧ r < (q : Int)) :
    ceilRuns (r + (q : Int) * k).natAbs q ≤ b ↔
      -(b : Int) ≤ k ∧ k + (residueFlag r : Int) ≤ b := by
  rw [ceil_box q b hq, Int.neg_mul, ← Int.mul_neg]
  have hqi : (0 : Int) < (q : Int) := by exact_mod_cast hq
  have low : (q : Int) * -(b : Int) ≤ r + (q : Int) * k ↔ -(b : Int) ≤ k := by
    constructor
    · intro h
      by_cases hh : -(b : Int) ≤ k
      · exact hh
      · have h' := Int.mul_le_mul_of_nonneg_left (a := k + 1) (b := -(b : Int))
          (c := (q : Int)) (by omega) (by omega)
        rw [Int.mul_add, Int.mul_one] at h'
        omega
    · intro h
      have h' := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hqi)
      omega
  have upperZero (h0 : r = 0) : (r + (q : Int) * k ≤ (q : Int) * b) ↔ k ≤ b := by
    rw [h0, Int.zero_add]
    constructor
    · intro h
      by_cases hh : k ≤ b
      · exact hh
      · have hm := Int.mul_lt_mul_of_pos_left (a := (b : Int)) (b := k) (by omega) hqi
        omega
    · exact (Int.mul_le_mul_of_nonneg_left · (Int.le_of_lt hqi))
  rw [low]
  by_cases h0 : r = 0
  · rw [upperZero h0]
    simp [residueFlag, h0]
  · simp only [residueFlag, h0, ite_false, Int.natCast_one]
    constructor
    · rintro ⟨hl, hu⟩
      refine ⟨hl, ?_⟩
      by_cases hh : k + 1 ≤ (b : Int)
      · exact hh
      · have hm := Int.mul_le_mul_of_nonneg_left (a := (b : Int)) (b := k)
          (c := (q : Int)) (by omega) (by omega)
        omega
    · rintro ⟨hl, hu⟩
      have hm := Int.mul_le_mul_of_nonneg_left hu (Int.le_of_lt hqi)
      rw [Int.mul_add, Int.mul_one] at hm
      exact ⟨hl, by omega⟩

structure QuotientArcs where
  forward : Nat → Nat
  reverse : Nat → Nat
  freeReverse : Nat → Nat

def QuotientArcs.net (A : QuotientArcs) (e : Nat) : Int :=
  (A.forward e : Int) - (A.reverse e : Int) - (A.freeReverse e : Int)

def QuotientArcs.paid (A : QuotientArcs) (r : Nat → Int) : Nat → Nat
  | 0 => 0
  | m + 1 => A.paid r m + (A.forward m + A.reverse m + residueFlag (r m))

private theorem edge_split (q : Nat) (hq : 0 < q) (r k : Int)
    (hr : 0 ≤ r ∧ r < (q : Int)) :
    ∃ p a z : Nat, (p : Int) - a - z = k ∧ z ≤ residueFlag r ∧
      p + a + residueFlag r = ceilRuns (r + (q : Int) * k).natAbs q := by
  let flag := residueFlag r
  let z := if k < 0 then flag else 0
  let p := k.toNat
  let a := (-k - (z : Int)).toNat
  have hf : flag ≤ 1 := by simp only [flag, residueFlag]; split <;> omega
  have hz : z ≤ flag := by simp only [z]; split <;> omega
  have hnet : (p : Int) - (a : Int) - (z : Int) = k := by
    by_cases hk : k < 0
    · simp only [z, hk, ite_true, a, p]
      omega
    · simp only [z, hk, ite_false, a, p]
      omega
  refine ⟨p, a, z, hnet, hz, Nat.le_antisymm ?_ ?_⟩
  · have h := (residue_edge_budget q _ hq r k hr).mp
      (Nat.le_refl (ceilRuns (r + (q : Int) * k).natAbs q))
    change -(↑(ceilRuns (r + (q : Int) * k).natAbs q) : Int) ≤ k ∧
      k + (flag : Int) ≤ ↑(ceilRuns (r + (q : Int) * k).natAbs q) at h
    by_cases hk : k < 0
    · have hz' : z = flag := ite_eq_left hk
      have hp : p = 0 := by dsimp [p]; omega
      have ha : (a : Int) = -k - (flag : Int) := by dsimp [a]; omega
      omega
    · have hz' : z = 0 := ite_eq_right hk
      have hp : (p : Int) = k := by dsimp [p]; omega
      have ha : a = 0 := by dsimp [a]; omega
      omega
  · apply (residue_edge_budget q _ hq r k hr).mpr
    change -(↑(p + a + flag) : Int) ≤ k ∧ k + (flag : Int) ≤ (↑(p + a + flag) : Int)
    omega

private theorem cost_compare (q : Nat) (r : Nat → Int) (A : QuotientArcs) (m : Nat)
    (h : ∀ e < m, ceilRuns (r e + (q : Int) * A.net e).natAbs q ≤
      A.forward e + A.reverse e + residueFlag (r e)) :
    transferCost q (fun e => r e + (q : Int) * A.net e) m ≤ A.paid r m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    exact Nat.add_le_add (ih (fun e he => h e (by omega))) (h m (by omega))

theorem fixed_residue_budget_iff (G : TransferGraph n m) (q B : Nat) (hq : 0 < q)
    (r x : Nat → Int) (hr : ∀ e < m, 0 ≤ r e ∧ r e < (q : Int)) :
    (∃ k : Nat → Int, G.balance (fun e => r e + (q : Int) * k e) = x ∧
      transferCost q (fun e => r e + (q : Int) * k e) m ≤ B) ↔
    ∃ A : QuotientArcs, (∀ e < m, A.freeReverse e ≤ residueFlag (r e)) ∧
      (∀ v, G.balance r v + (q : Int) * G.balance A.net v = x v) ∧ A.paid r m ≤ B := by
  classical
  constructor
  · rintro ⟨k, hk, hB⟩
    have h (e : Nat) : ∃ p a z : Nat,
        e < m → (p : Int) - a - z = k e ∧ z ≤ residueFlag (r e) ∧
          p + a + residueFlag (r e) = ceilRuns (r e + (q : Int) * k e).natAbs q := by
      by_cases he : e < m
      · obtain ⟨p, a, z, hh⟩ := edge_split q hq (r e) (k e) (hr e he)
        exact ⟨p, a, z, fun _ => hh⟩
      · exact ⟨0, 0, 0, fun h' => False.elim (he h')⟩
    let p (e : Nat) := Classical.choose (h e)
    let a (e : Nat) := Classical.choose (Classical.choose_spec (h e))
    let z (e : Nat) := Classical.choose (Classical.choose_spec (Classical.choose_spec (h e)))
    have he (e : Nat) := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h e)))
    let A : QuotientArcs := ⟨p, a, z⟩
    have hnet (v : Nat) : G.balance (fun e => r e + (q : Int) * A.net e) v = x v := by
      rw [G.balance_congr (g := fun e => r e + (q : Int) * k e)
        (fun e hh => by rw [show A.net e = k e from (he e hh).1]), hk]
    refine ⟨A, fun e hh => (he e hh).2.1, ?_, ?_⟩
    · intro v
      rw [← G.balance_add_scaled]
      exact hnet v
    · have hpaid (j : Nat) (hj : j ≤ m) :
          A.paid r j = transferCost q (fun e => r e + (q : Int) * k e) j := by
        induction j with
        | zero => rfl
        | succ j ih =>
          change A.paid r j + (p j + a j + residueFlag (r j)) =
            transferCost q (fun e => r e + (q : Int) * k e) j + _
          rw [ih (by omega), (he j (by omega)).2.2]
      rw [hpaid m (Nat.le_refl _)]
      exact hB
  · rintro ⟨A, hf, hb, hB⟩
    refine ⟨A.net, ?_, Nat.le_trans (cost_compare q r A m ?_) hB⟩
    · funext v
      rw [G.balance_add_scaled, hb]
    · intro e he
      apply (residue_edge_budget q _ hq (r e) (A.net e) (hr e he)).mpr
      have hz := hf e he
      unfold QuotientArcs.net
      omega

theorem inverse_forest_quotient_budget_iff (G : TransferGraph n m) (q B : Nat) (hq : 0 < q)
    (r : Nat → Int) (hr : ∀ k, n ≤ k → r k = 0) :
    (∃ s : Schedule, Valid s (fun _ => q) m ∧ s.length ≤ B ∧
      let x := G.balance (extract s)
      x 0 = 0 ∧ x 1 = 0 ∧ ∀ k, x (k+2) - 2 * x (k+1) + x k = r k) ↔
    partialSum r n = 0 ∧ moment r n = 0 ∧
      ∃ ρ : Nat → Int, (∀ e < m, 0 ≤ ρ e ∧ ρ e < (q : Int)) ∧
        G.IsForest (fun e => ρ e ≠ 0) ∧
        ∃ A : QuotientArcs, (∀ e < m, A.freeReverse e ≤ residueFlag (ρ e)) ∧
          (∀ v, G.balance ρ v + (q : Int) * G.balance A.net v = inverse r v) ∧
          A.paid ρ m ≤ B := by
  rw [transfer_inverse_budget_iff G q B hq r hr]
  constructor
  · rintro ⟨hS, hM, f, hf, hB⟩
    obtain ⟨g, hb, hc, hF⟩ := forest_representative G (fun _ => q) (fun _ _ => hq) f
    let ρ (e : Nat) := g e % (q : Int)
    have hqi : (0 : Int) < (q : Int) := by exact_mod_cast hq
    have hρ (e : Nat) (_ : e < m) : 0 ≤ ρ e ∧ ρ e < (q : Int) :=
      ⟨Int.emod_nonneg _ (Int.ne_of_gt hqi), Int.emod_lt_of_pos _ hqi⟩
    refine ⟨hS, hM, ρ, hρ, hF, (fixed_residue_budget_iff G q B hq ρ _ hρ).mp ?_⟩
    have eq : (fun e => ρ e + (q : Int) * (g e / (q : Int))) = g := by
      funext e
      exact (Int.add_comm ..).trans (Int.mul_ediv_add_emod ..)
    refine ⟨fun e => g e / (q : Int), ?_, ?_⟩
    · rw [eq, hb, hf]
    · rw [eq]
      exact Nat.le_trans (transferCost_mono hc) hB
  · rintro ⟨hS, hM, ρ, hρ, _, A, hA⟩
    obtain ⟨k, hk, hB⟩ := (fixed_residue_budget_iff G q B hq ρ _ hρ).mpr ⟨A, hA⟩
    exact ⟨hS, hM, _, hk, hB⟩

end LeanProofs.Research.CausalFiniteInverse
