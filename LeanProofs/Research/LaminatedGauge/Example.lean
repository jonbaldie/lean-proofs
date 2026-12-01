import Std

namespace LeanProofs.LaminatedGauge.Example

/-- Two three-cell courses. All first-course readings have cap exactly one;
    in the terminal course two readings are exact and one is only an upper bound. -/
structure Profile where
  a : Rat
  b : Rat
  c : Rat
  x : Rat
  y : Rat
  z : Rat

def feasible (p : Profile) : Prop :=
  (0 ≤ p.a ∧ p.a ≤ 1) ∧ (0 ≤ p.b ∧ p.b ≤ 1) ∧ (0 ≤ p.c ∧ p.c ≤ 1) ∧
  (0 ≤ p.x ∧ p.x ≤ 1) ∧ (0 ≤ p.y ∧ p.y ≤ 1) ∧ (0 ≤ p.z ∧ p.z ≤ 1) ∧
  p.b + p.c + p.x = 1 ∧ p.a + p.c + p.x = 1 ∧ p.a + p.b + p.x = 1 ∧
  p.x + p.y = 1 ∧ p.x + p.z = 1 ∧ p.y + p.z ≤ 1

/-- Load work of a unit-load spring whose rigidity is reduced by the lead cell loss. -/
def work (p : Profile) : Rat := 1 / (2 - p.a)

def inGrid (d : Nat) (p : Profile) : Prop :=
  ∀ v ∈ [p.a, p.b, p.c, p.x, p.y, p.z], ∃ k : Int, (d : Rat) * v = (k : Rat)

def coarse : Profile := ⟨0, 0, 0, 1, 0, 0⟩

def worst : Profile := ⟨1/4, 1/4, 1/4, 1/2, 1/2, 1/2⟩

private theorem lead_upper {p : Profile} (h : feasible p) : p.a ≤ 1/4 := by
  unfold feasible at h
  grind

/-- The cutoff error is a false pass, not a vacuous claim about an empty grid. -/
theorem false_pass :
    feasible coarse ∧ inGrid 1 coarse ∧
    (∀ p d, 0 < d → d < 4 → feasible p → inGrid d p → work p ≤ (8/15 : Rat)) ∧
    feasible worst ∧ inGrid 4 worst ∧ (8/15 : Rat) < work worst := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold feasible coarse
    decide +kernel
  · intro v hv
    simp [coarse] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨0, by decide +kernel⟩
    · exact ⟨1, by decide +kernel⟩
    · exact ⟨0, by decide +kernel⟩
  · intro p d hd h4 hp hg
    obtain ⟨k, hk⟩ := hg p.a (by simp)
    have hlow := hp.1.1
    have hhigh := lead_upper hp
    have hn : (0 : Rat) ≤ (d : Rat) := Rat.natCast_nonneg
    have hnon := Rat.mul_nonneg hn hlow
    have hlt : (d : Rat) < 4 := by exact Rat.natCast_lt_natCast.mpr h4
    have hu := Rat.mul_le_mul_of_nonneg_left hhigh hn
    have hk0 : (0 : Rat) ≤ (k : Rat) := by grind
    have hk1 : (k : Rat) < (1 : Rat) := by grind
    have hi0 : 0 ≤ k := Rat.intCast_le_intCast.mp (by simpa using hk0)
    have hi1 : k < 1 := Rat.intCast_lt_intCast.mp (by simpa using hk1)
    have hz : k = 0 := by omega
    have hdp : (0 : Rat) < (d : Rat) := Rat.natCast_pos.mpr hd
    have hprod : (d : Rat) * p.a = 0 := by simpa [hz] using hk
    have he : p.a = 0 := (Rat.mul_eq_zero.mp hprod).resolve_left (by grind)
    simp only [work, he]
    decide +kernel
  · unfold feasible worst
    decide +kernel
  · intro v hv
    simp [worst] at hv
    rcases hv with h | h <;> subst v
    · exact ⟨1, by decide +kernel⟩
    · exact ⟨2, by decide +kernel⟩
  · unfold work worst
    decide +kernel

end LeanProofs.LaminatedGauge.Example
