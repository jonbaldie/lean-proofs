import LeanProofs.Research.GaugePhase.ColorMinimax

namespace LeanProofs.GaugePhase

open Lean.Grind Std

private theorem swapTotals (f : Fin m → Fin n → Rat) :
    total (fun i => total (f i)) = total (fun j => total fun i => f i j) := by
  induction m with
  | zero => exact (GameSum.zero n).symm
  | succ m ih =>
    rw [GameSum.succ, ih (fun i => f i.succ)]
    simp only [GameSum.succ (n := m) (fun i => f i _)]
    rw [GameSum.add]

private def marginalMass (coord : Fin k → Fin n) (z : Fin k → Rat) (i : Fin n) :=
  total fun t => if i = coord t then z t else 0

private theorem marginal_payoff (coord : Fin k → Fin n) (z : Fin k → Rat) (f : Fin n → Rat) :
    total (fun i => f i * marginalMass coord z i) = total (fun t => f (coord t) * z t) := by
  unfold marginalMass
  simp only [← GameSum.scale]
  rw [swapTotals]
  congr 1
  funext t
  rw [← GameSum.pick (fun i => f i * z t) (coord t)]
  congr 1
  funext i
  split <;> simp_all [Rat.mul_zero]

private theorem marginal_probability (coord : Fin k → Fin n) (z : Fin k → Rat)
    (h : ∀ i, 0 ≤ z i) (hm : total z = 1) :
    (∀ i, 0 ≤ marginalMass coord z i) ∧ total (marginalMass coord z) = 1 := by
  refine ⟨fun i => GameSum.nonneg _ (fun t => by split <;> grind only), ?_⟩
  simpa only [Rat.one_mul, hm] using marginal_payoff coord z (fun _ => 1)

private theorem payoff_diff (z a b : Fin k → Rat) :
    total (fun i => (a i - b i) * z i) =
      total (fun i => a i * z i) - total (fun i => b i * z i) := by
  induction k with
  | zero => exact (Rat.sub_self (a := 0)).symm
  | succ k ih =>
    simp only [GameSum.succ]
    rw [ih (fun i => z i.succ) (fun i => a i.succ) (fun i => b i.succ)]
    grind only

/-- A rational saddle value for a finite matrix with nonempty row and column sets. -/
theorem rational_minimax {m n : Nat} (hm : 0 < m) (hn : 0 < n) (A : Fin m → Fin n → Rat) :
    ∃ (p : Rat) (x : Fin m → Rat) (y : Fin n → Rat),
      (∀ i, 0 ≤ x i) ∧ total x = 1 ∧ (∀ j, p ≤ total fun i => x i * A i j) ∧
      (∀ j, 0 ≤ y j) ∧ total y = 1 ∧ (∀ i, (total fun j => A i j * y j) ≤ p) := by
  let moves := (List.finRange m).flatMap fun i => (List.finRange n).map fun j => (i,j)
  have mem (i : Fin m) (j : Fin n) : (i,j) ∈ moves :=
    List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
  have hlen : 0 < moves.length := List.length_pos_iff.mpr
    (List.ne_nil_of_mem (mem ⟨0, hm⟩ ⟨0, hn⟩))
  let row (t : Fin moves.length) := moves[t].1
  let col (t : Fin moves.length) := moves[t].2
  let K (s t : Fin moves.length) := A (row t) (col s) - A (row s) (col t)
  obtain ⟨z, hz, hmass, hK⟩ := maximal_lottery hlen K (fun s t => by dsimp [K]; grind only)
  let x := marginalMass row z
  let y := marginalMass col z
  obtain ⟨hx, hxm⟩ := marginal_probability row z hz hmass
  obtain ⟨hy, hym⟩ := marginal_probability col z hz hmass
  let lower (j : Fin n) := total fun i => x i * A i j
  let upper (i : Fin m) := total fun j => A i j * y j
  have hle (i : Fin m) (j : Fin n) : upper i ≤ lower j := by
    obtain ⟨t, ht, he⟩ := List.mem_iff_getElem.mp (mem i j)
    have gain := hK ⟨t, ht⟩
    change 0 ≤ total (fun s => (A (row s) (moves[t].2) - A (moves[t].1) (col s)) * z s) at gain
    rw [he] at gain
    rw [payoff_diff z (fun s => A (row s) j) (fun s => A i (col s))] at gain
    unfold upper lower x y
    simp only [Rat.mul_comm (marginalMass row z _) _, marginal_payoff]
    grind only
  let j := (List.finRange n).minOn lower (List.ne_nil_of_mem (List.mem_finRange ⟨0, hn⟩))
  exact ⟨lower j, x, y, hx, hxm, fun l => List.apply_minOn_le_of_mem (List.mem_finRange l),
    hy, hym, fun i => hle i j⟩

end LeanProofs.GaugePhase
