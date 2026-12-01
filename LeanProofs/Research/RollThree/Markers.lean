import LeanProofs.Research.RollSpectrum.ThirdOrder

namespace RollThree.Markers

open RollSpectrum
open RollSpectrum.Substitution (siteSum siteSum_cells siteSum_congr)

/-- Count starts for which every cyclic lag in `lags` hits the marked symbol. -/
def hits (period : Nat) (stream : Nat → α) (marked : α → Bool) (lags : List Nat) : Nat :=
  siteSum period fun i => if lags.all (fun j => marked (stream ((i+j)%period))) then 1 else 0

private theorem isolated (d : Nat) (a : Nat) (ha : a < d) (v : Nat) :
    siteSum d (fun r => if r = a then v else 0) = v := by
  have aux (m : Nat) : siteSum m (fun r => if r = a then v else 0) =
      if a < m then v else 0 := by
    induction m with
    | zero => simp [siteSum]
    | succ m ih =>
      rw [siteSum, ih]
      split <;> split <;> split <;> omega
  simpa [ha] using aux d

/-- Sampling at multiples of a block length recovers *every* nonempty coarse
    marker correlation, with no phase synchronization of the readings. -/
theorem recovery (k n : Nat) (word : List Bool) (j : Nat) (js : List Nat) :
    let d := GuardCells.guardedStride k n
    let w := GuardCells.guardedRealize k n word
    hits w.length (GuardCells.periodicStream Cells.Cell.j w) ThirdOrder.isR
        ((j :: js).map (· * d)) =
      hits word.length (GuardCells.periodicStream false word) id (j :: js) := by
  dsimp only
  let d := GuardCells.guardedStride k n
  let a := ThirdOrder.rOffset k n
  have hd : 0 < d := GuardCells.guardedStride_pos k n
  have ha : a < d := by dsimp [a,d,ThirdOrder.rOffset, GuardCells.guardedStride]; omega
  unfold hits
  rw [GuardCells.guardedRealize_length, siteSum_cells]
  apply siteSum_congr
  intro q hq
  let v := if (j :: js).all (fun l => GuardCells.periodicStream false word ((q+l)%word.length)) then 1 else 0
  change _ = v
  rw [← isolated d a ha v]
  apply siteSum_congr
  intro r hr
  have hw := Nat.zero_lt_of_lt hq
  have sample (l : Nat) :
      ThirdOrder.isR (GuardCells.periodicStream Cells.Cell.j (GuardCells.guardedRealize k n word)
          ((q*d+r+l*d)%(word.length*d))) =
      (GuardCells.periodicStream false word ((q+l)%word.length) && decide (r=a)) := by
    have heq : q*d+r+l*d = (q+l)*d+r := by rw [Nat.add_mul]; omega
    rw [GuardCells.guardedRealize_stream, heq, Substitution.substitute_at_cyclic_cell hd _ _ hw,
      Substitution.div_of_lt d r hd hr, Nat.add_zero, Substitution.mod_of_lt d r hd hr,
      ThirdOrder.guardedProfile_r]
  rw [List.all_map]
  change (if (j :: js).all (fun l => ThirdOrder.isR (GuardCells.periodicStream Cells.Cell.j
    (GuardCells.guardedRealize k n word) ((q*d+r+l*d)%(word.length*d)))) then 1 else 0) = _
  by_cases h : r = a
  · simp only [ite_eq_left h, v, sample, decide_eq_true h, Bool.and_true]
  · simp [sample, h]

/-- The physical statistic is taken over the whole cell circle, not only at
    starts already known to be block boundaries. -/
def measurement (k n : Nat) (word : List Bool) (lags : List Nat) : Nat :=
  let w := GuardCells.guardedRealize k n word
  hits w.length (GuardCells.periodicStream Cells.Cell.j w) ThirdOrder.isR
    (lags.map (· * GuardCells.guardedStride k n))

theorem stream_eq (word : List Bool) : GuardCells.periodicStream false word = wordOfList word := by
  funext i
  simp only [GuardCells.periodicStream, Substitution.cyclicWordOfList,
    List.headD_eq_head?_getD, List.head?_drop, wordOfList]

private theorem sums_eq (p : Nat) (f : Nat → Nat) : siteSum p f = sumSites p f := by
  induction p with
  | zero => rfl
  | succ p ih => exact congrArg (· + f p) ih

theorem pair_readout (k n : Nat) (word : List Bool) (l : Nat) :
    measurement k n word [0,l] = naturalCorrelation word.length (wordOfList word) l := by
  rw [measurement, recovery, stream_eq, hits, sums_eq]
  apply sumSites_congr
  intro i _
  simp [indicator, (wordOfList_periodic word).at_mod]

theorem four_readout (k n : Nat) (word : List Bool) :
    measurement k n word [0,1,2,3] = sumSites word.length (fun i =>
      let w := wordOfList word
      indicator (w i && w (i+1) && w (i+2) && w (i+3))) := by
  rw [measurement, recovery, stream_eq, hits, sums_eq]
  apply sumSites_congr
  intro i _
  simp [indicator, (wordOfList_periodic word).at_mod, Bool.and_assoc]

end RollThree.Markers
