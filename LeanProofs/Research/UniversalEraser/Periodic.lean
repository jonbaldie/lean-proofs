import LeanProofs.Research.UniversalEraser.PeriodicFactor

namespace LeanProofs.Research.UniversalEraser

open LeanProofs.Results.EraserFork LeanProofs.Research.ProtectedEraser

/-- After four letters the two rows for even and odd lengths repeat. -/
def familyIndex (n : Nat) : Nat := if n < 4 then n else 4 + n % 2

private theorem familyIndex_succ (n : Nat) :
    familyIndex (n + 1) = nextFamily (familyIndex n) := by
  simp only [familyIndex, nextFamily]
  split <;> split <;> split <;> omega

private theorem next_row {n : Nat} {s : List Int}
    (hs : s ∈ families[familyIndex n]?.getD []) (x : Letter) :
    ∃ t ∈ families[familyIndex (n + 1)]?.getD [],
      ∀ j ∈ t, period j = x ∧ ∃ i ∈ s, (i, j) ∈ arcs := by
  have checked := checked_family
  simp only [familyCheck, List.all_eq_true, List.any_eq_true, List.contains_iff_mem] at checked
  have hk : familyIndex n < 6 := by unfold familyIndex; split <;> omega
  have hx : x ∈ ([.a, .b, .c] : Word) := by cases x <;> decide
  obtain ⟨t, ht, h⟩ := checked _ (List.mem_range.mpr hk) s hs x hx
  refine ⟨t, familyIndex_succ n ▸ ht, fun j hj => ?_⟩
  have edge := (List.mem_filter.mp (h j hj)).2
  simpa only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.contains_iff_mem] using edge

private theorem terminal_edge {k : Nat} {u : Int} (h : (k, u) ∈ terminalTests)
    {s : List Int} (hs : s ∈ families[k]?.getD []) : ∃ j ∈ s, (j, u) ∈ ends := by
  have checked := checked_terminal
  simp only [terminalCheck, List.all_eq_true, List.any_eq_true, List.contains_iff_mem] at checked
  exact checked (k, u) h s hs

/-- The prefix ending just after position `5 * w.length + j` reduces to `w`. The cut can be zero
    for the empty target, which starts at offset -1. -/
private def Reached (w : Word) (j : Int) : Prop :=
  let cut := 5 * (w.length : Int) + j + 1
  0 ≤ cut ∧ Steps (factor 0 cut) w

private theorem erase_suffix {p gap w : Word} (keep : Steps p w) (erase : Steps gap []) :
    Steps (p ++ gap) w := by
  have remove : Steps (p ++ gap) p := by simpa using Steps.context p [] erase
  exact remove.trans keep

private theorem reached_next {w : Word} {i j : Int} (prev : Reached w i)
    (arc : (i, j) ∈ arcs) :
    Reached (w ++ [period (5 * ((w.length + 1 : Nat) : Int) + j)]) j := by
  obtain ⟨order, erased⟩ := arcs_sound _ arc
  change i < j + 5 at order
  let a := 5 * (w.length : Int) + i + 1
  let b := 5 * ((w.length + 1 : Nat) : Int) + j
  obtain ⟨start, prefixRun⟩ := prev
  change 0 ≤ a at start
  have hab : a ≤ b := by dsimp [a, b]; omega
  have hg : Steps (factor a b) [] := by
    rw [show a = 5 * (w.length : Int) + (i + 1) by dsimp [a]; omega,
        show b = 5 * (w.length : Int) + (j + 5) by dsimp [b]; omega]
    exact erase_shift w.length erased
  have retained : Steps (factor 0 b) w := by
    rw [factor_append start hab]
    exact erase_suffix prefixRun hg
  have extend := Steps.context [] [period b] retained
  simp only [Reached, List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
  constructor
  · change 0 ≤ b + 1; omega
  · change Steps (factor 0 (b + 1)) (w ++ [period b])
    rw [factor_append (show 0 ≤ b by omega) (show b ≤ b + 1 by omega), factor_single]
    simpa using extend

/-- At least one set in the row consists entirely of reachable offsets. -/
private def HasRow (w : Word) : Prop :=
  ∃ s ∈ families[familyIndex w.length]?.getD [], ∀ j ∈ s, Reached w j

private theorem row_extend {w : Word} (row : HasRow w) (x : Letter) : HasRow (w ++ [x]) := by
  obtain ⟨s, hs, run⟩ := row
  obtain ⟨y, hy⟩ := rotate_surj (w.length + 1) x
  obtain ⟨t, ht, transitions⟩ := next_row hs y
  refine ⟨t, by simpa using ht, ?_⟩
  intro j hj
  obtain ⟨letter, i, hi, arc⟩ := transitions j hj
  have step := reached_next (run i hi) arc
  rwa [period_shift, letter, hy] at step

private theorem row_of_word (w : Word) : HasRow w := by
  have append_row (tail pre : Word) (h : HasRow pre) : HasRow (pre ++ tail) := by
    induction tail generalizing pre with
    | nil => simpa using h
    | cons x xs ih => simpa using ih (pre ++ [x]) (row_extend h x)
  have initial : HasRow [] := by
    refine ⟨[-1], by decide, ?_⟩
    intro j hj
    have eq : j = -1 := by simpa using hj
    subst j
    exact ⟨by decide, .refl []⟩
  simpa using append_row w [] initial

theorem terminal_reach (w : Word) (u : Int) (h : (familyIndex w.length, u) ∈ terminalTests) :
    Steps (factor 0 (5 * (w.length : Int) + u)) w := by
  obtain ⟨s, hs, run⟩ := row_of_word w
  obtain ⟨j, hj, edge⟩ := terminal_edge h hs
  obtain ⟨order, erase⟩ := ends_sound _ edge
  change j < u at order
  obtain ⟨start, prefixRun⟩ := run j hj
  rw [factor_append start (show 5 * (w.length : Int) + j + 1 ≤ 5 * w.length + u by omega)]
  apply erase_suffix prefixRun
  simpa only [Int.add_assoc] using erase_shift w.length erase

/-- The length of the shared prefix at order `n`. -/
def periodicLength (n : Nat) : Nat :=
  if n = 0 then 0 else if n = 2 then 13 else 5 * n + 5 - n % 2

private theorem terminal_for_length {m n : Nat} (hn : 0 < n) (hm : m ≤ n) (near : n ≤ m + 1) :
    (familyIndex m, (periodicLength n : Int) - 5 * (m : Int)) ∈ terminalTests := by
  rcases (show n = m ∨ n = m + 1 by omega) with hnm | hnm
  all_goals
    subst n
    by_cases small : m < 4
    · obtain rfl | rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      all_goals first | omega | decide
    · have hm2 : m ≠ 2 := by omega
      have hm0 : m ≠ 0 := by omega
      have hsucc : m + 1 ≠ 2 := by omega
      rcases (show m % 2 = 0 ∨ m % 2 = 1 by omega) with he | he
      all_goals
        simp_all [terminalTests, familyIndex, periodicLength, Nat.add_mod] <;> omega

private theorem reach_from_top_two {s : Word} {n : Nat}
    (top : ∀ w : Word, w.length ≤ n → n ≤ w.length + 1 → Steps s w)
    (d : Nat) (w : Word) (h : w.length + d = n) : Steps s w := by
  match d with
  | 0 => exact top w (by omega) (by omega)
  | 1 => exact top w (by omega) (by omega)
  | d + 2 =>
    have pad := reach_from_top_two top d (.a :: .a :: w) (by simp; omega)
    exact pad.trans (.tail (Step.pair [] w .a) (.refl w))

/-- A single protected prefix reduces to every ternary target of length at most `n`. -/
theorem periodic_host (n : Nat) : Host (factor 0 (periodicLength n : Int)) n := by
  refine ⟨factor_adj _ _, ?_⟩
  intro w hw
  by_cases hn : n = 0
  · subst n
    have h : w = [] := by simpa using hw
    subst w
    exact .refl []
  · apply reach_from_top_two (n := n) (d := n - w.length) (w := w) ?_ (by omega)
    intro t ht near
    have reach := terminal_reach t ((periodicLength n : Int) - 5 * (t.length : Int))
      (terminal_for_length (by omega) ht near)
    rwa [show 5 * (t.length : Int) + (↑(periodicLength n) - 5 * (t.length : Int)) =
      ↑(periodicLength n) by omega] at reach

theorem periodic_host_length (n : Nat) :
    (factor 0 (periodicLength n : Int)).length = periodicLength n := by
  simp [factor_length]

theorem periodic_upper_bound (n : Nat) :
    ∃ source : Word, Host source n ∧ source.length ≤ 5 * n + 5 := by
  refine ⟨_, periodic_host n, ?_⟩
  rw [periodic_host_length]
  unfold periodicLength
  split <;> (try split) <;> omega

end LeanProofs.Research.UniversalEraser
