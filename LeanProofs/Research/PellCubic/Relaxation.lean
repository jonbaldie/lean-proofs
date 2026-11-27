import LeanProofs.Research.PellCubic.Grid
import Init.Grind.Ordered.Field

namespace PellCubic
open Std Lean.Grind

section
variable {F : Type u} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
attribute [local instance] Ring.intCast

def fieldMoment (m k : Nat) (u : Int → F) : F :=
  ((grid m).map (fun x => ((x^k : Int) : F)*u x)).sum

def FieldFeasible (m : Nat) (u : Int → F) : Prop :=
  (∀ x ∈ grid m, -1 ≤ u x ∧ u x ≤ 1) ∧
    fieldMoment m 0 u = 0 ∧ fieldMoment m 1 u = 0 ∧ fieldMoment m 2 u = 0

private theorem cast_mono {a b : Int} (h : a ≤ b) : (a : F) ≤ (b : F) := by
  have hg := OrderedRing.nonneg_intCast_of_nonneg (R := F) (b-a) (by omega)
  rw [Ring.intCast_sub] at hg
  grind

private theorem pointwise_support (r : Nat) (x : Int) (u : F) (hlo : -1 ≤ u) (hhi : u ≤ 1) :
    ((gridQ r x : Int) : F)*u ≤ ((gridQ r x * profile r x : Int) : F) := by
  rw [Ring.intCast_mul]
  unfold profile
  generalize gridQ r x = z
  by_cases hp : 0 < z
  · rw [Int.sign_eq_one_of_pos hp, Ring.intCast_one]
    exact OrderedRing.mul_le_mul_of_nonneg_left hhi
      (OrderedRing.nonneg_intCast_of_nonneg _ (by omega))
  by_cases hn : z < 0
  · rw [Int.sign_eq_neg_one_of_neg hn, Ring.intCast_neg_one]
    exact OrderedRing.mul_le_mul_of_nonpos_left hlo
      (OrderedRing.nonpos_intCast_of_nonpos _ (by omega))
  have : z = 0 := by omega
  rw [this, Ring.intCast_zero]
  grind

private theorem sum_support (xs : List Int) (r : Nat) (u : Int → F)
    (hb : ∀ x ∈ xs, -1 ≤ u x ∧ u x ≤ 1) :
    (xs.map (fun x => ((x^3 : Int) : F)*u x)).sum ≤
      (((xs.map (fun x => gridQ r x * profile r x)).sum : Int) : F) +
        (((r : Int)^2 : Int) : F)*(xs.map (fun x => ((x^1 : Int) : F)*u x)).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil, Ring.intCast_zero]
    grind
  | cons x xs ih =>
    have ⟨hl, hh⟩ := hb x (by simp)
    have hp := pointwise_support r x (u x) hl hh
    have hi := ih fun y hy => hb y (by simp [hy])
    have hq : x^3 = gridQ r x + (r : Int)^2*x^1 := by unfold gridQ; grind
    simp only [List.map_cons, List.sum_cons, Ring.intCast_add]
    rw [hq, Ring.intCast_add, Ring.intCast_mul]
    grind only

theorem field_relaxation_upper (m r : Nat) (u : Int → F)
    (hb : ∀ x ∈ grid m, -1 ≤ u x ∧ u x ≤ 1) (hfirst : fieldMoment m 1 u = 0) :
    fieldMoment m 3 u ≤ (envelope m r : F) := by
  have hs := sum_support (grid m) r u hb
  change fieldMoment m 3 u ≤ (envelope m r : F) +
    (((r : Int)^2 : Int) : F)*fieldMoment m 1 u at hs
  rw [hfirst] at hs
  grind

omit [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
private theorem cast_sum_scale (xs : List Int) (u : Int → Int) (k : Nat) (c : F) :
    (xs.map (fun x => ((x^k : Int) : F)*((u x : F)*c))).sum =
    (((xs.map (fun x => x^k*u x)).sum : Int) : F)*c := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil, Ring.intCast_zero]
    grind
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Ring.intCast_add, Ring.intCast_mul, ih]
    grind only

theorem field_relaxation_exact (m r : Nat) (d : Int) (hr : 0 < r) (hm : r ≤ m)
    (hd₀ : -(r : Int) ≤ d) (hd₁ : d ≤ r)
    (hd : (m : Int)*(m+1)-2*(r : Int)^2 = 2*d) :
    ∃ u : Int → F, FieldFeasible m u ∧ fieldMoment m 3 u = (envelope m r : F) ∧
      ∀ v : Int → F, FieldFeasible m v → fieldMoment m 3 v ≤ fieldMoment m 3 u := by
  let R : F := ((r : Int) : F)
  have hpos : 0 < R := OrderedRing.pos_intCast_of_pos _ (by omega)
  have hne := Preorder.ne_of_gt hpos
  have hinv := Field.mul_inv_cancel hne
  let n := relaxationNumerator r d
  obtain ⟨hb,hz,hf,hs,he⟩ := relaxation_attains m r d hr hm hd₀ hd₁ hd
  let u : Int → F := fun x => (n x : F)*R⁻¹
  have moments (k : Nat) : fieldMoment m k u = (moment m k n : F)*R⁻¹ :=
    cast_sum_scale (grid m) n k _
  have hu : FieldFeasible m u := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x _
      have ⟨hl,hh⟩ := hb x
      have low := cast_mono (F := F) hl
      have high := cast_mono (F := F) hh
      rw [Ring.intCast_neg] at low
      change -R ≤ (n x : F) at low
      change (n x : F) ≤ R at high
      have hp := Preorder.le_of_lt ((Field.IsOrdered.inv_pos_iff).mpr hpos)
      have low' := OrderedRing.mul_le_mul_of_nonneg_right low hp
      have high' := OrderedRing.mul_le_mul_of_nonneg_right high hp
      change -1 ≤ (n x : F)*R⁻¹ ∧ (n x : F)*R⁻¹ ≤ 1
      grind only
    · rw [moments, show moment m 0 n = 0 from hz, Ring.intCast_zero, Semiring.zero_mul]
    · rw [moments, show moment m 1 n = 0 from hf, Ring.intCast_zero, Semiring.zero_mul]
    · rw [moments, show moment m 2 n = 0 from hs, Ring.intCast_zero, Semiring.zero_mul]
  have hobj : fieldMoment m 3 u = (envelope m r : F) := by
    rw [moments, show moment m 3 n = (r : Int)*envelope m r from he, Ring.intCast_mul]
    change (R*(envelope m r : F))*R⁻¹ = _
    grind only
  exact ⟨u, hu, hobj, fun v hv => hobj ▸ field_relaxation_upper m r v hv.1 hv.2.2.1⟩

end
end PellCubic
