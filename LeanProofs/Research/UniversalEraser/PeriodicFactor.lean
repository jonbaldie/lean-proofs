import LeanProofs.Research.UniversalEraser.PeriodicTable

namespace LeanProofs.Research.UniversalEraser
open LeanProofs.Results.EraserFork LeanProofs.Research.ProtectedEraser

theorem factor_length (i j : Int) : (factor i j).length = (j - i).toNat := by
  simp [factor]

theorem factor_single (i : Int) : factor i (i + 1) = [period i] := by
  simp [factor, show i + 1 - i = 1 by omega, List.range_succ]

theorem factor_append {i j k : Int} (hij : i ≤ j) (hjk : j ≤ k) :
    factor i k = factor i j ++ factor j k := by
  unfold factor
  rw [show (k - i).toNat = (j - i).toNat + (k - j).toNat by omega,
    List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  change period (i + (↑((j - i).toNat + a) : Int)) = period (j + ↑a)
  rw [Int.natCast_add]
  congr 1
  omega

private theorem period_congr {i j : Int} (h : i % 15 = j % 15) : period i = period j := by
  simp only [period, h]

private theorem period_rules (i : Int) :
    period (i + 5) = other (other (period i)) ∧ period i ≠ period (i + 1) := by
  have table : ∀ r : Fin 15, period ((r.val : Int) + 5) = other (other (period r.val)) ∧
      period r.val ≠ period ((r.val : Int) + 1) := by decide
  let r : Fin 15 := ⟨(i % 15).toNat, by omega⟩
  have hr : (r.val : Int) = i % 15 := by dsimp [r]; omega
  have atOffset (d : Int) : period (i + d) = period ((r.val : Int) + d) := by
    apply period_congr
    rw [hr]
    simp [Int.add_emod]
  have atZero : period i = period r.val := by simpa using atOffset 0
  rw [atZero, atOffset 5, atOffset 1]
  exact table r

private theorem factor_adj_prev (i : Int) (n : Nat) :
    AdjFrom (some (period (i - 1))) (factor i (i + n)) := by
  induction n generalizing i with
  | zero => simp [factor, AdjFrom]
  | succ n ih =>
    rw [factor_append (j := i + 1) (by omega) (by omega), factor_single]
    have tail := ih (i + 1)
    have ne := (period_rules (i - 1)).2
    simp only [Int.sub_add_cancel] at ne
    refine ⟨Or.inr (fun h => ne (Option.some.inj h)), ?_⟩
    change AdjFrom (some (period i)) (factor (i + 1) (i + ((n + 1 : Nat) : Int)))
    simpa only [Int.add_sub_cancel,
      show i + 1 + (n : Int) = i + ((n + 1 : Nat) : Int) by omega] using tail

theorem factor_adj (i j : Int) : AdjFrom none (factor i j) := by
  by_cases hij : i ≤ j
  · have prev := factor_adj_prev i (j - i).toNat
    rw [show i + ((j - i).toNat : Int) = j by omega] at prev
    cases h : factor i j with
    | nil => trivial
    | cons x xs => rw [h] at prev; exact ⟨Or.inl rfl, prev.2⟩
  · simp [factor, show (j - i).toNat = 0 by omega, AdjFrom]

/-- Translation by five places permutes the alphabet by the inverse of `other`. -/
def rotate : Nat → Letter → Letter
  | 0, x => x
  | n + 1, x => other (other (rotate n x))

theorem period_shift (k : Nat) (i : Int) :
    period (5 * (k : Int) + i) = rotate k (period i) := by
  induction k with
  | zero => simp [rotate]
  | succ k ih =>
    rw [show 5 * ((k + 1 : Nat) : Int) + i = (5 * (k : Int) + i) + 5 by omega,
      (period_rules _).1, ih]
    rfl

theorem rotate_surj (k : Nat) (y : Letter) : ∃ x, rotate k x = y := by
  induction k generalizing y with
  | zero => exact ⟨y, rfl⟩
  | succ k ih =>
    obtain ⟨x, hx⟩ := ih (other y)
    exact ⟨x, by rw [rotate, hx]; cases y <;> rfl⟩

private theorem other_inj {x y : Letter} (h : other x = other y) : x = y := by
  cases x <;> cases y <;> simp_all [other]

private theorem rotate_inj (k : Nat) {x y : Letter} (h : rotate k x = rotate k y) : x = y := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (other_inj (other_inj h))

private theorem rotate_steps (k : Nat) {s t : Word} (h : Steps s t) :
    Steps (s.map (rotate k)) (t.map (rotate k)) := by
  induction h with
  | refl => exact .refl _
  | tail step _ ih =>
    apply Steps.tail _ ih
    cases step with
    | pair p q x => simpa using Step.pair (p.map _) (q.map _) (rotate k x)
    | sandwich p q x y hxy =>
      simpa using Step.sandwich (p.map _) (q.map _) (rotate k x) (rotate k y)
        (fun eq => hxy (rotate_inj k eq))

theorem erase_shift (k : Nat) {i j : Int} (h : Steps (factor i j) []) :
    Steps (factor (5 * (k : Int) + i) (5 * (k : Int) + j)) [] := by
  have shifted : factor (5 * (k : Int) + i) (5 * (k : Int) + j) =
      (factor i j).map (rotate k) := by
    unfold factor
    rw [show 5 * (k : Int) + j - (5 * (k : Int) + i) = j - i by omega, List.map_map]
    apply List.map_congr_left
    intro a _
    simpa [Int.add_assoc] using period_shift k (i + (a : Int))
  simpa [shifted] using rotate_steps k h
end LeanProofs.Research.UniversalEraser
