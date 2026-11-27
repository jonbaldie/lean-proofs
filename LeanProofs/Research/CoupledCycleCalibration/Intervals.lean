import LeanProofs.Research.CoupledCycleCalibration.Proof

namespace LeanProofs.Research.CalibrationIntervals

structure Band where
  length : Int
  positive : 0 < length
  moment : Int
  decrease : Nat
  increase : Nat

def Band.lower (b : Band) : Int := - (-(b.moment - b.decrease) / b.length)
def Band.upper (b : Band) : Int := (b.moment + b.increase) / b.length

def Band.Fits (b : Band) (slope : Int) : Prop :=
  b.moment - b.decrease ≤ slope * b.length ∧ slope * b.length ≤ b.moment + b.increase

theorem Band.fits_iff (b : Band) (v : Int) :
    b.Fits v ↔ b.lower ≤ v ∧ v ≤ b.upper := by
  have lo := Int.le_ediv_iff_mul_le (a := -v) (b := -(b.moment - b.decrease)) b.positive
  rw [Int.neg_mul] at lo
  have hi := Int.le_ediv_iff_mul_le (a := v) (b := b.moment + b.increase) b.positive
  simp only [Band.Fits, Band.lower, Band.upper]
  rw [hi]
  constructor <;> intro h <;> refine ⟨?_, h.2⟩
  · have := lo.mpr (by omega)
    omega
  · have := lo.mp (by omega)
    omega

private theorem greatest_lower (head : Band) (tail : List Band) :
    ∃ winner ∈ head :: tail, ∀ b ∈ head :: tail, b.lower ≤ winner.lower := by
  induction tail generalizing head with
  | nil => exact ⟨head, by simp, by simp⟩
  | cons first rest ih =>
    obtain ⟨winner, hw, hmax⟩ := ih first
    by_cases h : head.lower ≤ winner.lower
    · exact ⟨winner, List.mem_cons_of_mem _ hw, fun b hb => by
        rcases List.mem_cons.mp hb with rfl | hb
        · exact h
        · exact hmax b hb⟩
    · exact ⟨head, by simp, fun b hb => by
        rcases List.mem_cons.mp hb with rfl | hb
        · exact Int.le_refl _
        · exact Int.le_trans (hmax b hb) (by omega)⟩

/-- A pair of bands suffices to certify failure of common integer calibration. -/
theorem calibration_iff (bands : List Band) :
    (∃ v, ∀ b ∈ bands, b.Fits v) ↔
      ∀ a ∈ bands, ∀ b ∈ bands, a.lower ≤ b.upper := by
  constructor
  · rintro ⟨v, h⟩ a ha b hb
    exact Int.le_trans ((a.fits_iff v).mp (h a ha)).1 ((b.fits_iff v).mp (h b hb)).2
  · intro h
    cases bands with
    | nil => exact ⟨0, by simp⟩
    | cons head tail =>
      obtain ⟨winner, hw, hmax⟩ := greatest_lower head tail
      exact ⟨winner.lower, fun b hb => (b.fits_iff _).mpr ⟨hmax b hb, h winner hw b hb⟩⟩

/-- For nonempty input, the greatest lower endpoint is the least feasible slope. -/
theorem least_calibration (head : Band) (tail : List Band)
    (h : ∀ a ∈ head :: tail, ∀ b ∈ head :: tail, a.lower ≤ b.upper) :
    ∃ winner ∈ head :: tail,
      (∀ b ∈ head :: tail, b.Fits winner.lower) ∧
      ∀ v, (∀ b ∈ head :: tail, b.Fits v) → winner.lower ≤ v := by
  obtain ⟨winner, hw, hmax⟩ := greatest_lower head tail
  refine ⟨winner, hw, fun b hb => (b.fits_iff _).mpr ⟨hmax b hb, h winner hw b hb⟩, ?_⟩
  exact fun v fits => ((winner.fits_iff v).mp (fits winner hw)).1

open LeanProofs.Research.CoupledCycleCalibration in
structure Cycle where
  residual : Nat → Int
  length : Nat
  length_ge_two : 2 ≤ length
  decrease : Nat
  increase : Nat

def transfer (r : Nat → Int) (t : Int) : Nat → Int
  | 0 => r 0 - t
  | 1 => r 1 + t
  | k + 2 => r (k + 2)

open LeanProofs.Research.CoupledCycleCalibration

private theorem transfer_invariants (r : Nat → Int) (t : Int) (n : Nat) (hn : 2 ≤ n) :
    sum (transfer r t) n = sum r n ∧ moment (transfer r t) n = moment r n + t := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  clear hn
  induction k with
  | zero => simp [sum, moment, transfer]; omega
  | succ k ih =>
    have hs : k + 1 + 2 = k + 2 + 1 := by omega
    rw [hs]
    change sum (transfer r t) (k + 2) + r (k + 2) = sum r (k + 2) + r (k + 2) ∧
      moment (transfer r t) (k + 2) + ((k + 2 : Nat) : Int) * r (k + 2) =
        moment r (k + 2) + ((k + 2 : Nat) : Int) * r (k + 2) + t
    rw [ih.1, ih.2]
    omega

def Cycle.band (c : Cycle) : Band :=
  ⟨c.length, by have := c.length_ge_two; omega, moment c.residual c.length, c.decrease,
    c.increase⟩

def Cycle.Repairs (c : Cycle) (v : Int) : Prop :=
  ∃ t : Int, -(c.decrease : Int) ≤ t ∧ t ≤ c.increase ∧
    ∃ x, Fits (transfer c.residual t) c.length x v

theorem Cycle.repairs_iff (c : Cycle) (v : Int) :
    c.Repairs v ↔ sum c.residual c.length = 0 ∧ c.band.Fits v := by
  constructor
  · rintro ⟨t, hlo, hhi, hfit⟩
    have eqs := (fits_iff (transfer c.residual t) c.length v).mp hfit
    rw [(transfer_invariants _ _ _ c.length_ge_two).1,
      (transfer_invariants _ _ _ c.length_ge_two).2] at eqs
    refine ⟨eqs.1, ?_⟩
    simp only [Cycle.band, Band.Fits, Int.mul_comm v]
    omega
  · rintro ⟨hs, hb⟩
    simp only [Cycle.band, Band.Fits, Int.mul_comm v] at hb
    let t : Int := (c.length : Int) * v - moment c.residual c.length
    have it := transfer_invariants c.residual t c.length c.length_ge_two
    refine ⟨t, by dsimp [t]; omega, by dsimp [t]; omega,
      (fits_iff _ _ _).mpr ⟨it.1.trans hs, ?_⟩⟩
    rw [it.2]
    dsimp [t]
    omega

/-- Balanced cycles with independent bounded seam adjustments calibrate together exactly
when every rounded lower endpoint is at most every rounded upper endpoint. -/
theorem joint_repair_iff (cycles : List Cycle) :
    (∃ v, ∀ c ∈ cycles, c.Repairs v) ↔
      (∀ c ∈ cycles, sum c.residual c.length = 0) ∧
        (∀ c ∈ cycles, ∀ d ∈ cycles, c.band.lower ≤ d.band.upper) := by
  constructor
  · rintro ⟨v, h⟩
    refine ⟨fun c hc => ((c.repairs_iff v).mp (h c hc)).1, ?_⟩
    intro c hc d hd
    exact Int.le_trans ((c.band.fits_iff v).mp ((c.repairs_iff v).mp (h c hc)).2).1
      ((d.band.fits_iff v).mp ((d.repairs_iff v).mp (h d hd)).2).2
  · rintro ⟨hzero, hb⟩
    have pairs : ∀ c ∈ cycles.map Cycle.band, ∀ d ∈ cycles.map Cycle.band,
        c.lower ≤ d.upper := by
      intro c hc d hd
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
      obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hd
      exact hb a ha b hb'
    obtain ⟨v, hv⟩ := (calibration_iff _).mpr pairs
    exact ⟨v, fun c hc => (c.repairs_iff v).mpr ⟨hzero c hc, hv _ (List.mem_map_of_mem hc)⟩⟩

end LeanProofs.Research.CalibrationIntervals
