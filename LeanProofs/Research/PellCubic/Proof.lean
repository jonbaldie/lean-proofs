import LeanProofs.Research.PellCubic.Threshold
import LeanProofs.Research.PellCubic.Support
import LeanProofs.Research.PellCubic.Uniqueness
import LeanProofs.Research.PellCubic.Families
import LeanProofs.Research.PellCubic.Relaxation

namespace PellCubic

def maximizer (r h : Nat) (d : Int) : Int → Int :=
  if d < 0 then centralWord r h else outerWord r h

/-- Uniqueness is pointwise on the interval on which the moments are taken. -/
structure ExactMaximum (m : Nat) (w : Int → Int) (M : Int) : Prop where
  feasible : Feasible m w
  attains : moment m 3 w = M
  upper : ∀ u, Feasible m u → moment m 3 u ≤ M
  unique : ∀ u, Feasible m u → moment m 3 u = M → ∀ x ∈ grid m, u x = w x

private structure Classified (m r : Nat) (h d : Int) (u : Int → Int) : Prop where
  value : moment m 3 u = envelope m r - gap r h d
  support : let k := if d < 0 then h else (r : Int)-h
            ∀ x ∈ grid m, x ≠ 0 → x ≠ (r : Int) → x ≠ -(r : Int) →
              x ≠ k → x ≠ -k → u x = profile r x
  index : gridSum m (fun x => rootIndex r x * u x) =
    gridSum m (fun x => rootIndex r x * profile r x)
  indexSq : gridSum m (fun x => (rootIndex r x)^2 * u x) =
    gridSum m (fun x => (rootIndex r x)^2 * profile r x)

private theorem classify (m r : Nat) (h d : Int) (u : Int → Int)
    (hh : 0 < h) (hr : 144*h^2 < (r : Int)) (hm : r ≤ m)
    (hd : d = -h ∨ d = h) (hp : doubledDefect m r = 2*d) (hu : Feasible m u)
    (hw : envelope m r - gap r h d ≤ moment m 3 u) : Classified m r h d u := by
  let xs := edits m r u
  have hsmall := Int.mul_nonneg (show 0 ≤ h-1 by omega) (show 0 ≤ h by omega)
  have hlt : h < (r : Int) := by grind only
  have hpos : 0 < (r : Int) := by omega
  have hbudget := gap_le_budget r h d hh hlt
  have hcost := edits_cost m r u hu
  have hun := edits_unit m r u hu
  have h₁ := edits_total m r u (fun x => x^1)
  have he₁ : moment m 1 (profile r) = 2*d := (profile_first m r hm).trans hp
  change total xs _ = moment m 1 u - moment m 1 (profile r) at h₁
  rw [hu.2.2.1, he₁] at h₁
  have hf : total xs (fun z => z.1*z.2) = -2*d := by
    simp only [Int.pow_one] at h₁
    omega
  have h₂ := edits_total m r u (fun x => x^2)
  change total xs _ = moment m 2 u - moment m 2 (profile r) at h₂
  rw [hu.2.2.2,(profile_even_moments m r).2] at h₂
  have hs := separateMoments xs r h d hh (by grind only) (by rcases hd with rfl | rfl <;> omega)
    hun (by dsimp [xs]; omega) hf h₂
  obtain ⟨hb, hc⟩ := band_moments r h d xs hpos hun hs
  obtain ⟨he, hloc⟩ := nearOptimum r h d _ hh hr hd hb (by rw [hc]; dsimp [xs]; omega)
  rw [hc] at he
  have hi := hs.indexMoment
  have hi₂ := hs.indexSquare
  rw [edits_total m r u (rootIndex r)] at hi
  rw [edits_total m r u (fun x => (rootIndex r x)^2)] at hi₂
  exact ⟨by dsimp [xs] at he; omega, site_support m r h d u hpos hu hloc,
    by omega, by omega⟩

/-- Exact unrestricted cubic extremum on every grid in the arithmetic window. -/
theorem cubic_extremum (m r h : Nat) (d : Int) (hm : r ≤ m) (hh : 0 < h)
    (hr : 144*(h : Int)^2 < (r : Int)) (hd : d = -(h : Int) ∨ d = (h : Int))
    (hp : doubledDefect m r = 2*d) :
    ExactMaximum m (maximizer r h d) (envelope m r - gap r h d) := by
  have hh' : 0 < (h : Int) := by omega
  have hs := Int.mul_nonneg (show 0 ≤ (h : Int)-1 by omega) (show 0 ≤ (h : Int) by omega)
  have hr' : h < r := by
    have : (h : Int) < r := by grind only
    omega
  have hw : Feasible m (maximizer r h d) ∧
      moment m 3 (maximizer r h d) = envelope m r - gap r h d := by
    rcases hd with rfl | rfl
    · simpa [maximizer,gap,hh] using
        central_attains m r h hm hh hr' (by change doubledDefect m r = _; omega)
    · simpa [maximizer,gap,show ¬(h : Int) < 0 by omega] using
        outer_attains m r h hm hh hr' hp
  have H := classify m r (h : Int) d
  refine ⟨hw.1, hw.2, ?_, ?_⟩
  · intro u hu
    by_cases hi : envelope m r - gap r h d ≤ moment m 3 u
    · exact Int.le_of_eq (H u hh' hr hm hd hp hu hi).value
    · omega
  · intro u hu he
    let w := maximizer r h d
    have A := H u hh' hr hm hd hp hu (Int.le_of_eq he.symm)
    have B := H w hh' hr hm hd hp hw.1 (Int.le_of_eq hw.2.symm)
    let k : Int := if d < 0 then h else (r : Int)-h
    apply fiveSite_unique m r k u w (by dsimp [k]; split <;> omega)
      (by dsimp [k]; split <;> omega) (by omega)
    · intro x hx h₀ h₁ h₂ h₃ h₄
      exact (A.support x hx h₀ h₁ h₂ h₃ h₄).trans (B.support x hx h₀ h₁ h₂ h₃ h₄).symm
    · exact hu.2.1.trans hw.1.2.1.symm
    · exact hu.2.2.1.trans hw.1.2.2.1.symm
    · exact hu.2.2.2.trans hw.1.2.2.2.symm
    · exact A.index.trans B.index.symm
    · exact A.indexSq.trans B.indexSq.symm

section
open Std Lean.Grind
variable {F : Type u} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
attribute [local instance] Ring.intCast

/-- Both optima are attained and their difference in the ordered field is exactly the stated gap. -/
theorem exact_integrality_gap (m r h : Nat) (d : Int) (hm : r ≤ m) (hh : 0 < h)
    (hr : 144*(h : Int)^2 < (r : Int)) (hd : d = -(h : Int) ∨ d = (h : Int))
    (hp : doubledDefect m r = 2*d) :
    let w := maximizer r h d
    ExactMaximum m w (envelope m r - gap r h d) ∧
      ∃ v : Int → F, FieldFeasible m v ∧ fieldMoment m 3 v = (envelope m r : F) ∧
        (∀ u, FieldFeasible m u → fieldMoment m 3 u ≤ fieldMoment m 3 v) ∧
        fieldMoment m 3 v - (moment m 3 w : F) = (gap r h d : F) := by
  dsimp only
  have H := cubic_extremum m r h d hm hh hr hd hp
  have hh' : 0 < (h : Int) := by omega
  have hs := Int.mul_nonneg (show 0 ≤ (h : Int)-1 by omega) (show 0 ≤ (h : Int) by omega)
  have hlt : (h : Int) < r := by grind only
  obtain ⟨v,hv,he,hu⟩ := field_relaxation_exact (F := F) m r d (by omega) hm
    (by rcases hd with rfl | rfl <;> omega) (by rcases hd with rfl | rfl <;> omega) hp
  refine ⟨H,v,hv,he,hu,?_⟩
  rw [he,H.attains,Ring.intCast_sub]
  grind only

end

/-- Every seed with a nonzero defect yields arbitrarily large exact extrema of that defect. -/
theorem unbounded_cubic_extrema (m₀ r₀ h N : Nat) (d : Int) (hm : r₀ ≤ m₀) (hh : 0 < h)
    (hd : d = -(h : Int) ∨ d = (h : Int)) (hp : doubledDefect m₀ r₀ = 2*d) :
    ∃ m r : Nat, N < r ∧ r ≤ m ∧ doubledDefect m r = 2*d ∧
      ExactMaximum m (maximizer r h d)
        ((r : Int)^4-(r : Int)^2 + 2*d*((r : Int)^2+d) - gap r h d) := by
  obtain ⟨m,r,hr,hm',he⟩ := unbounded_pell_family m₀ r₀ (max N (144*h^2)) hm
  have big : (144*h^2 : Nat) < r := by omega
  have big' : 144*(h : Int)^2 < (r : Int) := by exact_mod_cast big
  refine ⟨m,r,by omega,hm',he.trans hp,?_⟩
  rw [← envelope_closed m r d hm' (he.trans hp)]
  exact cubic_extremum m r h d hm' hh big' hd (he.trans hp)

end PellCubic
