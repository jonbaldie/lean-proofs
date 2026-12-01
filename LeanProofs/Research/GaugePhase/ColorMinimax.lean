import LeanProofs.Research.GaugePhase.ColorFarkas

namespace LeanProofs.GaugePhase

open Lean.Grind Std
open OrderedRing Field.IsOrdered

private theorem blockSum (f : Fin (m+n) → Rat) :
    total f = total (fun i => f (i.castAdd n)) + total (fun i => f (i.natAdd m)) := by
  simp only [total, sum, List.finRange, List.map_ofFn, Function.comp_def]
  rw [List.ofFn_add (n := m) (m := n), List.sum_append]
  rfl

private def unitEntry (i j : Fin n) : Rat := if i = j then 1 else 0

private theorem unitRow (x : Fin n → Rat) (i : Fin n) :
    total (fun j => unitEntry i j * x j) = x i := by
  rw [← GameSum.pick x i]
  congr 1
  funext j
  by_cases h : j = i
  · simp [unitEntry, h, Rat.one_mul]
  · simp [unitEntry, h, Ne.symm h, Rat.zero_mul]

private theorem unitCol (x : Fin n → Rat) (j : Fin n) :
    total (fun i => x i * unitEntry i j) = x j := by
  rw [← GameSum.pick x j]
  congr 1
  funext i
  by_cases h : i = j <;> simp [unitEntry, h, Rat.mul_one, Rat.mul_zero]

private theorem zero_of_zero_mass (x : Fin n → Rat) (hx : ∀ i, 0 ≤ x i)
    (hm : total x = 0) : ∀ i, x i = 0 := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [GameSum.succ] at hm
    have hh := hx 0
    have ht := GameSum.nonneg (fun i => x i.succ) (fun i => hx i.succ)
    exact Fin.cases (by grind only) (ih _ (fun i => hx i.succ) (by grind only))

private theorem normalizeLottery (K : Fin n → Fin n → Rat) (x : Fin n → Rat)
    (hx : ∀ i, 0 ≤ x i) (hm : 0 < total x)
    (hv : ∀ i, 0 ≤ total (fun j => K i j * x j)) :
    ∃ z : Fin n → Rat, (∀ i, 0 ≤ z i) ∧ total z = 1 ∧
      ∀ i, 0 ≤ total (fun j => K i j * z j) := by
  let c := (total x)⁻¹
  have hc : 0 ≤ c := Rat.le_of_lt (inv_pos_iff.mpr hm)
  refine ⟨fun i => c * x i, fun i => mul_nonneg hc (hx i), ?_, ?_⟩
  · rw [GameSum.scale]
    exact Field.inv_mul_cancel (by grind only)
  · intro i
    have eqn : (fun j => K i j * (c * x j)) = (fun j => c * (K i j * x j)) := by
      funext j
      grind only
    rw [eqn, GameSum.scale]
    exact mul_nonneg hc (hv i)

/-- A rational lottery whose payoff against each pure opponent is nonnegative
for a skew-symmetric game, using rows for the opponents. -/
theorem maximal_lottery {n : Nat} (hn : 0 < n) (K : Fin n → Fin n → Rat)
    (skew : ∀ i j, K i j = -K j i) :
    ∃ z : Fin n → Rat, (∀ i, 0 ≤ z i) ∧ total z = 1 ∧
      ∀ i, 0 ≤ total (fun j => K i j * z j) := by
  let a : Fin ((n+n)+1) → Fin n → Rat :=
    Fin.cases (fun _ => 1) (Fin.addCases K unitEntry)
  let b : Fin ((n+n)+1) → Rat := Fin.cases (-1) (fun _ => 0)
  rcases farkas a b with ⟨x, hx⟩ | ⟨w, hw, he, hneg⟩
  · have hm := hx 0
    simp [a, b, Rat.one_mul] at hm
    refine normalizeLottery K x ?_ (by grind only) ?_
    · intro i
      simpa only [a, b, Fin.cases_succ, Fin.addCases_right, unitRow, Rat.zero_add] using hx (i.natAdd n).succ
    · intro i
      simpa [a, b, Rat.zero_add] using hx (i.castAdd n).succ
  · let z (i : Fin n) := w (i.castAdd n).succ
    have hz (i : Fin n) : 0 ≤ z i := hw _
    have ht : 0 < w 0 := by
      rw [GameSum.succ] at hneg
      simp [b, Rat.mul_zero, GameSum.zero, Rat.add_zero] at hneg
      grind only
    have gain (j : Fin n) : 0 < total (fun i => K j i * z i) := by
      have hj := he j
      rw [GameSum.succ, blockSum] at hj
      simp only [a, Fin.cases_zero, Fin.cases_succ, Fin.addCases_left, Fin.addCases_right,
        Rat.mul_one] at hj
      rw [unitCol (fun i : Fin n => w (i.natAdd n).succ)] at hj
      have flip : (fun i => w (i.castAdd n).succ * K i j) =
          (fun i => (-1 : Rat) * (K j i * z i)) := by
        funext i
        rw [skew i j]
        dsimp [z]
        grind only
      rw [flip, GameSum.scale] at hj
      have := hw (j.natAdd n).succ
      grind only
    apply normalizeLottery K z hz _ (fun j => Rat.le_of_lt (gain j))
    have h0 := GameSum.nonneg z hz
    apply Classical.byContradiction
    intro h
    have heq := zero_of_zero_mass z hz (by grind only)
    have hg := gain ⟨0, hn⟩
    simp only [heq, Rat.mul_zero, GameSum.zero] at hg
    exact Rat.lt_irrefl hg

end LeanProofs.GaugePhase
