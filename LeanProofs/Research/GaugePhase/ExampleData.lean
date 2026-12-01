import LeanProofs.Research.GaugePhase.Flow

namespace LeanProofs.GaugePhase.Example

private def typeOf (i : Cells 6) : Nat := i.val % 5

private def adjacent (i j : Cells 6) : Bool :=
  let a := typeOf i
  let b := typeOf j
  (a + 1) % 5 == b || (b + 1) % 5 == a

/-- A five-course cycle with one course split into two nonadjacent units. -/
def splitCycle : Graph 6 := ⟨adjacent, by decide +kernel, by decide +kernel⟩

def splitPrice (i : Cells 6) : Rat := if typeOf i = 0 then 1/10 else 1/5

def sample (i : Nat) : Pattern 6 := fun j => typeOf j == i || typeOf j == (i+2)%5

private def splitLottery : Lottery 6 :=
  [(sample 0, 1/5), (sample 1, 1/5), (sample 2, 1/5), (sample 3, 1/5), (sample 4, 1/5)]

instance independentDecidable {G : Graph n} (s : Pattern n) : Decidable (G.Independent s) := by
  unfold Graph.Independent
  infer_instance

def splitColor : ColoringWitness splitCycle (2/5) where
  lottery := splitLottery
  valid := by
    intro e he
    simp [splitLottery] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  mass := by decide +kernel
  marginal := by decide +kernel

private def allPatterns : (n : Nat) → List (Pattern n)
  | 0 => [fun i => i.elim0]
  | n+1 => (allPatterns n).flatMap fun s => [Fin.cases false s, Fin.cases true s]

private theorem mem_allPatterns (s : Pattern n) : s ∈ allPatterns n := by
  induction n with
  | zero =>
    simp only [allPatterns, List.mem_singleton]
    funext i
    exact i.elim0
  | succ n ih =>
    simp only [allPatterns, List.mem_flatMap]
    refine ⟨fun i => s i.succ, ih _, ?_⟩
    have hcases : Fin.cases (s 0) (fun i => s i.succ) = s := by
      funext i
      exact Fin.cases (motive := fun i => Fin.cases (s 0) (fun j => s j.succ) i = s i)
        rfl (fun _ => rfl) i
    cases hs : s 0
    · rw [hs] at hcases
      simp [hcases]
    · rw [hs] at hcases
      simp [hcases]

def splitDual : WeightWitness splitCycle (2/5) where
  weights := splitPrice
  nonnegative := by decide +kernel
  mass := by decide +kernel
  bound := by
    intro s hs
    have h : (allPatterns 6).all
        (fun t => decide (splitCycle.Independent t → weight splitPrice t ≤ 2/5)) = true := by
      decide +kernel
    exact (of_decide_eq_true (List.all_eq_true.mp h s (mem_allPatterns s))) hs

def splitFlow : EdgeFlow splitCycle splitPrice where
  flow := fun i j => if splitCycle.adj i j then (5/2 : Rat) * splitPrice i * splitPrice j else 0
  nonneg := by decide +kernel
  symmetric := by decide +kernel
  support := by decide +kernel
  degree := by decide +kernel

theorem split_has_edge : ∃ i j, splitCycle.adj i j = true := ⟨0,1, by decide +kernel⟩

theorem split_sample_optimal : splitCycle.Independent (sample 0) ∧
    weight splitPrice (sample 0) = 2/5 := by decide +kernel

theorem split_nonregular :
    ((List.finRange 6).filter (splitCycle.adj 0)).length = 2 ∧
    ((List.finRange 6).filter (splitCycle.adj 1)).length = 3 := by decide +kernel

end LeanProofs.GaugePhase.Example
