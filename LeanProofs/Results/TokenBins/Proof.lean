import Lean

namespace LeanProofs.Results.TokenBins

abbrev State := Nat × Nat

inductive Step : State → State → Prop
  | left (a b : Nat) : Step (a + 2, b) (a, b + 1)
  | right (a b : Nat) : Step (a, b + 3) (a + 1, b)

inductive Steps : State → State → Prop
  | refl (s) : Steps s s
  | tail {s t u} : Step s t → Steps t u → Steps s u

def Terminal (s : State) : Prop := ∀ t, ¬ Step s t

theorem terminal_iff (a b : Nat) : Terminal (a,b) ↔ a < 2 ∧ b < 3 := by
  constructor
  · intro h
    constructor
    · by_cases ha : a < 2
      · exact ha
      · have he : a = (a - 2) + 2 := by omega
        apply False.elim
        apply h (a - 2, b + 1)
        simpa only [← he] using Step.left (a - 2) b
    · by_cases hb : b < 3
      · exact hb
      · have he : b = (b - 3) + 3 := by omega
        apply False.elim
        apply h (a + 1, b - 3)
        simpa only [← he] using Step.right a (b - 3)
  · rintro ⟨ha,hb⟩ t h
    cases h <;> omega

private theorem step_decreases {s t : State} (h : Step s t) : t.1 + t.2 < s.1 + s.2 := by
  cases h <;> omega

/-- No matter how the moves are chosen, play cannot continue forever. -/
theorem no_infinite_play (run : Nat → State) : ¬ (∀ n, Step (run n) (run (n + 1))) := by
  intro h
  have bound (n : Nat) : (run n).1 + (run n).2 + n ≤ (run 0).1 + (run 0).2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have decrease := step_decreases (h n)
      omega
  have := bound ((run 0).1 + (run 0).2 + 1)
  omega

def residue (s : State) : Nat := (s.1 + 2 * s.2) % 5

theorem step_invariants {s t : State} (h : Step s t) :
    residue s = residue t ∧ (s ≠ (0,0) ↔ t ≠ (0,0)) := by
  cases h <;> simp [residue] <;> omega

theorem invariants {s t : State} (h : Steps s t) :
    residue s = residue t ∧ (s ≠ (0,0) ↔ t ≠ (0,0)) := by
  induction h with
  | refl => simp
  | tail h _ ih =>
    have hs := step_invariants h
    exact ⟨hs.1.trans ih.1, hs.2.trans ih.2⟩

theorem exists_terminal (s : State) : ∃ t, Steps s t ∧ Terminal t := by
  have go : ∀ n, ∀ s : State, s.1 + s.2 = n → ∃ t, Steps s t ∧ Terminal t := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rintro ⟨a,b⟩ hn
      by_cases ha : a ≥ 2
      · have he : a = (a - 2) + 2 := by omega
        have hn' : (a - 2) + (b + 1) < n := by omega
        obtain ⟨t, ht, hterm⟩ := ih _ hn' ((a - 2), b + 1) rfl
        exact ⟨t, Steps.tail (by simpa only [← he] using Step.left (a - 2) b) ht, hterm⟩
      · by_cases hb : b ≥ 3
        · have he : b = (b - 3) + 3 := by omega
          have hn' : (a + 1) + (b - 3) < n := by omega
          obtain ⟨t, ht, hterm⟩ := ih _ hn' (a + 1, b - 3) rfl
          exact ⟨t, Steps.tail (by simpa only [← he] using Step.right a (b - 3)) ht, hterm⟩
        · exact ⟨(a,b), Steps.refl _, (terminal_iff a b).2 ⟨by omega, by omega⟩⟩
  exact go (s.1 + s.2) s rfl

theorem terminal_unique {s t u : State} (ht : Steps s t) (hu : Steps s u)
    (tt : Terminal t) (tu : Terminal u) : t = u := by
  rcases t with ⟨a,b⟩
  rcases u with ⟨c,d⟩
  have ⟨ha,hb⟩ := (terminal_iff a b).1 tt
  have ⟨hc,hd⟩ := (terminal_iff c d).1 tu
  have hres := (invariants ht).1.symm.trans (invariants hu).1
  have hpos := (invariants ht).2.symm.trans (invariants hu).2
  simp [residue] at hres
  have aa : a = 0 ∨ a = 1 := by omega
  have bb : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  have cc : c = 0 ∨ c = 1 := by omega
  have dd : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases aa with rfl | rfl <;> rcases bb with rfl | rfl | rfl <;> rcases cc with rfl | rfl <;> rcases dd with rfl | rfl | rfl <;> simp_all

/-- Every start has exactly one reachable terminal state. -/
theorem unique_terminal_outcome (s : State) :
    ∃ t, Steps s t ∧ Terminal t ∧ ∀ u, Steps s u → Terminal u → u = t := by
  obtain ⟨t, ht, hterminal⟩ := exists_terminal s
  exact ⟨t, ht, hterminal, fun u hu hut => terminal_unique hu ht hut hterminal⟩

end LeanProofs.Results.TokenBins
