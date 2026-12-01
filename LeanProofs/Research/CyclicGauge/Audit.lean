import LeanProofs.Research.CyclicGauge.Grid
import LeanProofs.Research.CyclicGauge.Ring
import LeanProofs.Research.CyclicGauge.Optimization
import LeanProofs.Research.CyclicGauge.Energy

namespace LeanProofs.CyclicGauge

open Lean.Grind Std

variable {m : Nat}

/-- A feasible profile on a grid and total slice selected by a signed inspection circuit. -/
def AuditGrid (gauges : List (Gauge (m+2))) (x : Frame (m+2)) : Prop :=
  exposed gauges x ∧ ∃ d : Nat, 0 < d ∧ d < m+2 ∧ OnGrid d x ∧
    ∃ k : Int, CycleSource (box m ++ gauges) d k ∧ (d : Rat) * x.total = (k : Rat)

/-- A denominator and a finite vector of numerators encode every retained frame. -/
theorem AuditGrid.encode {gauges : List (Gauge (m+2))} {x : Frame (m+2)} (h : AuditGrid gauges x) :
    ∃ d : Fin (m+2), 0 < d.val ∧ ∃ j : Fin (m+2) → Fin (d.val+1),
      ∀ i, (d.val : Rat) * (cell i).read x = ((j i).val : Rat) := by
  classical
  obtain ⟨hx, d, hd, hdn, hg, _⟩ := h
  refine ⟨⟨d, hdn⟩, hd, ?_⟩
  have enc (i : Fin (m+2)) : ∃ j : Fin (d+1), (d : Rat) * (cell i).read x = (j.val : Rat) := by
    let c := cell i
    obtain ⟨ku, hu⟩ := hg.2 c.src
    obtain ⟨kv, hv⟩ := hg.2 c.dst
    obtain ⟨kt, ht⟩ := hg.1
    let z := kv - ku + c.turn * kt
    have he : (d : Rat) * c.read x = (z : Rat) := by
      simp only [Gauge.read, z, Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul, ← hu, ← hv, ← ht]
      grind
    obtain ⟨hl, hr⟩ := box_read hx i
    have hd' : (0 : Rat) ≤ (d : Rat) := Rat.natCast_nonneg
    have hzp : (0 : Rat) ≤ (z : Rat) := he ▸ Rat.mul_nonneg hd' hl
    have hzd : (z : Rat) ≤ (d : Rat) := by
      have hle := Rat.mul_le_mul_of_nonneg_left hr hd'
      simpa [c, he, Rat.mul_one] using hle
    have hzp' : 0 ≤ z := Rat.intCast_le_intCast.mp (by simpa using hzp)
    have hzd' : z ≤ (d : Int) := Rat.intCast_le_intCast.mp (by rwa [Rat.intCast_natCast])
    refine ⟨⟨z.toNat, by omega⟩, ?_⟩
    simpa [c, ← Rat.intCast_natCast, Int.toNat_of_nonneg hzp'] using he
  exact ⟨fun i => Classical.choose (enc i), fun i => Classical.choose_spec (enc i)⟩

/-- Exact grid reduction for every score with no interior chord peak. -/
theorem grid_dominates (gauges : List (Gauge (m+2))) (score : Frame (m+2) → Rat)
    (hscore : NoPeak seam (box m ++ gauges) score) {x : Frame (m+2)} (hx : exposed gauges x) :
    ∃ y, AuditGrid gauges y ∧ score x ≤ score y := by
  obtain ⟨y, hy, hpin, hs⟩ := pinned_dominates (box_traps gauges) hscore hx
  exact ⟨y, ⟨hy, pinned_cycle_grid hy hpin⟩, hs⟩

/-- A grid bound is exact, not a relaxation. If no frames are admissible, both sides are vacuous. -/
theorem grid_iff (gauges : List (Gauge (m+2))) (score : Frame (m+2) → Rat) (limit : Rat)
    (hscore : NoPeak seam (box m ++ gauges) score) :
    (∀ x, exposed gauges x → score x ≤ limit) ↔
    (∀ y, AuditGrid gauges y → score y ≤ limit) := by
  constructor
  · exact fun h y hy => h y hy.1
  · intro h x hx
    obtain ⟨y, hy, hxy⟩ := grid_dominates gauges score hscore hx
    exact Rat.le_trans hxy (h y hy)

/-- Discarding the cycle test still gives an exact audit, including with a valid smaller cutoff. -/
theorem cutoff_grid_iff (gauges : List (Gauge (m+2))) (score : Frame (m+2) → Rat) (limit : Rat)
    (hscore : NoPeak seam (box m ++ gauges) score) (keep : Nat → Prop)
    (hkeep : ∀ d k, 0 < d → d < m+2 → CycleSource (box m ++ gauges) d k → keep d) :
    (∀ x, exposed gauges x → score x ≤ limit) ↔
    (∀ y, exposed gauges y → (∃ d, 0 < d ∧ d < m+2 ∧ keep d ∧ OnGrid d y) → score y ≤ limit) := by
  constructor
  · exact fun h y hy _ => h y hy
  · intro h
    apply (grid_iff gauges score limit hscore).mpr
    rintro y ⟨hy, d, hd, hn, hg, k, hc, _⟩
    exact h y hy ⟨d, hd, hn, hkeep d k hd hn hc, hg⟩

private theorem chord_read (g : Gauge n) (x d : Frame n) (l r : Rat) :
    (r+l)*g.read x = l*g.read (x.move d r) + r*g.read (x.move d.neg l) := by
  simp only [Gauge.read_move, Gauge.read_neg]
  grind

private theorem no_peak_compliance (gauges : List (Gauge (m+2)))
    (weight intact degrade : Fin (m+2) → Rat)
    (hw : ∀ i, 0 ≤ weight i) (hd : ∀ i, 0 ≤ degrade i) (hk : ∀ i, degrade i < intact i) :
    NoPeak seam (box m ++ gauges) (fun x =>
      compliance (List.finRange (m+2)) weight intact degrade (fun i => (cell i).read x)) := by
  intro x d l r hl hr hleft hright
  have hpos (y : Frame (m+2)) (hy : exposed gauges y) (i : Fin (m+2)) :
      0 < intact i - degrade i * (cell i).read y := by
    have hle := Rat.mul_le_mul_of_nonneg_left (box_read hy i).2 (hd i)
    have := hk i
    grind
  exact Or.symm (compliance_no_peak _ _ _ _ _ _ _ r l hr hl (fun i _ => hw i)
    (fun i _ => hpos _ hright i) (fun i _ => hpos _ hleft i) (fun i _ => chord_read (cell i) x d l r))

/-- Robust static compliance for a determinate load with cellwise affine rigidity. -/
theorem compliance_audit_iff (gauges : List (Gauge (m+2))) (weight intact degrade : Fin (m+2) → Rat)
    (limit : Rat) (hw : ∀ i, 0 ≤ weight i) (hd : ∀ i, 0 ≤ degrade i) (hk : ∀ i, degrade i < intact i) :
    (∀ x, exposed gauges x →
      compliance (List.finRange (m+2)) weight intact degrade (fun i => (cell i).read x) ≤ limit) ↔
    (∀ y, AuditGrid gauges y →
      compliance (List.finRange (m+2)) weight intact degrade (fun i => (cell i).read y) ≤ limit) :=
  grid_iff gauges _ limit (no_peak_compliance gauges weight intact degrade hw hd hk)

end LeanProofs.CyclicGauge
