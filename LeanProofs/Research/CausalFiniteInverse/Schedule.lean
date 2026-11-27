import LeanProofs.Research.CausalFiniteInverse.Proof
import LeanProofs.Research.BoundedRunCompression.Vector

namespace LeanProofs.Research.CausalFiniteInverse

open BoundedRunCompression

def need (r : Nat → Int) (caps : Nat → Nat) (n : Nat) : Nat :=
  vectorNeed (inverse r) caps n

theorem schedule_budget_iff (r : Nat → Int) (caps : Nat → Nat) (n B : Nat)
    (hr : ∀ k, n ≤ k → r k = 0) (hc : ∀ i < n, 0 < caps i) :
    (∃ s : Schedule, Valid s caps n ∧ s.length ≤ B ∧
      extract s 0 = 0 ∧ extract s 1 = 0 ∧
      ∀ k, extract s (k+2) - 2 * extract s (k+1) + extract s k = r k) ↔
    partialSum r n = 0 ∧ moment r n = 0 ∧ need r caps n ≤ B := by
  constructor
  · rintro ⟨s, hs, hB, h0, h1, hd⟩
    have hx := inverse_unique r (extract s) h0 h1 hd
    have hm := (finite_support_iff r n hr).mp (hx ▸ extract_tail hs)
    have hl := vector_lower_bound s caps n hc hs
    rw [hx] at hl
    exact ⟨hm.1, hm.2, Nat.le_trans hl hB⟩
  · rintro ⟨h0, h1, hB⟩
    have ht := (finite_support_iff r n hr).mpr ⟨h0, h1⟩
    let s := grouped (inverse r) caps n
    have hx : extract s = inverse r := by
      funext i
      rw [show s = grouped (inverse r) caps n from rfl, extract_grouped]
      split
      · rfl
      · exact (ht i (by omega)).symm
    refine ⟨s, grouped_valid _ _ _ hc, ?_, ?_⟩
    · change (grouped (inverse r) caps n).length ≤ B
      rw [grouped_length _ _ _ hc]
      exact hB
    · rw [hx]
      exact ⟨inverse_zero r, inverse_one r, inverse_difference r⟩

end LeanProofs.Research.CausalFiniteInverse
