import LeanProofs.Research.GaugePhase.Graph

namespace LeanProofs.GaugePhase.GameSum

open Lean.Grind Std

theorem succ (f : Fin (n+1) → Rat) : total f = f 0 + total (fun i => f i.succ) := by
  simp [total, sum, List.finRange_succ, List.map_map, Function.comp_def]

theorem zero (n : Nat) : total (fun _ : Fin n => (0 : Rat)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [succ, ih, Rat.zero_add]

theorem add (f g : Fin n → Rat) : total (fun i => f i + g i) = total f + total g := by
  induction n with
  | zero => simp [total, sum, Rat.zero_add]
  | succ n ih => rw [succ, succ f, succ g, ih]; grind only

theorem scale (c : Rat) (f : Fin n → Rat) : total (fun i => c * f i) = c * total f := by
  induction n with
  | zero => exact (Rat.mul_zero c).symm
  | succ n ih => rw [succ, succ f, ih]; grind only

theorem nonneg (f : Fin n → Rat) (h : ∀ i, 0 ≤ f i) : 0 ≤ total f := by
  induction n with
  | zero => exact Rat.le_refl (a := 0)
  | succ n ih =>
    rw [succ]
    exact Rat.add_nonneg (h 0) (ih _ (fun i => h i.succ))

theorem pick (f : Fin n → Rat) (j : Fin n) :
    total (fun i => if i = j then f i else 0) = f j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [succ, Fin.succ_ne_zero, ↓reduceIte, zero, Rat.add_zero]
    · rw [succ]
      simpa [Ne.symm (Fin.succ_ne_zero k), Rat.zero_add] using ih (fun i => f i.succ) k

end LeanProofs.GaugePhase.GameSum
