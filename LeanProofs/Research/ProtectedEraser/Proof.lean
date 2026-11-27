import LeanProofs.Results.EraserFork.Proof
import Lean

namespace LeanProofs.Research.ProtectedEraser

open LeanProofs.Results.EraserFork

def AdjFrom : Option Letter → Word → Prop
  | _, [] => True
  | p, x :: xs => (p = none ∨ p ≠ some x) ∧ AdjFrom (some x) xs

def choose (p : Option Letter) (x : Letter) : Letter :=
  match p, x with
  | some .a, .b => .c | some .b, .a => .c
  | some .a, .c => .b | some .c, .a => .b
  | some .b, .c => .a | some .c, .b => .a
  | _, .a => .b | _, .b => .c | _, .c => .a

theorem choose_ne (p : Option Letter) (x : Letter) : choose p x ≠ x := by
  cases p with
  | none => cases x <;> decide
  | some letter => cases letter <;> cases x <;> decide

theorem choose_prev (p : Option Letter) (x : Letter) :
    p = none ∨ p ≠ some (choose p x) := by
  cases p with
  | none => simp
  | some letter => cases letter <;> cases x <;> decide

def block (y x : Letter) : Word := [y,x,y,x,y,x]

theorem block_keep (y x : Letter) (h : y ≠ x) : Steps (block y x) [x] := by
  apply Steps.tail (show Step (block y x) [y,y,x] from ?_) ?_
  · simpa [block] using Step.sandwich [y] [y,x] x y (Ne.symm h)
  · exact Steps.tail (Step.pair [] [x] y) (.refl _)

theorem block_erase (y x : Letter) (h : y ≠ x) : Steps (block y x) [] := by
  apply Steps.tail (show Step (block y x) [x,y,x] from ?_) ?_
  · simpa [block] using Step.sandwich [] [x,y,x] y x h
  · exact Steps.tail (Step.sandwich [] [] x y (Ne.symm h)) (.refl _)

def encode : Option Letter → Word → Word
  | _, [] => []
  | p, x :: xs => block (choose p x) x ++ encode (some x) xs

theorem encode_adj (p : Option Letter) (w : Word) : AdjFrom p (encode p w) := by
  induction w generalizing p with
  | nil => simp [encode, AdjFrom]
  | cons x xs ih =>
    simp only [encode, block, List.cons_append, List.nil_append, AdjFrom]
    exact ⟨choose_prev p x, Or.inr (by simpa using choose_ne p x),
      Or.inr (by simpa using Ne.symm (choose_ne p x)),
      Or.inr (by simpa using choose_ne p x),
      Or.inr (by simpa using Ne.symm (choose_ne p x)),
      Or.inr (by simpa using choose_ne p x), ih (some x)⟩

theorem encode_length (p : Option Letter) (w : Word) : (encode p w).length = 6 * w.length := by
  induction w generalizing p with
  | nil => simp [encode]
  | cons x xs ih => simp [encode, block, ih, Nat.mul_succ]

theorem encode_keep (p : Option Letter) (w : Word) : Steps (encode p w) w := by
  induction w generalizing p with
  | nil => exact .refl _
  | cons x xs ih =>
    simp only [encode]
    exact (Steps.context [] (encode (some x) xs) (block_keep _ _ (choose_ne p x))).trans
      (by simpa using Steps.context [x] [] (ih (some x)))

theorem encode_erase (p : Option Letter) (w : Word) : Steps (encode p w) [] := by
  induction w generalizing p with
  | nil => exact .refl _
  | cons x xs ih =>
    simp only [encode]
    exact (Steps.context [] (encode (some x) xs) (block_erase _ _ (choose_ne p x))).trans
      (by simpa using ih (some x))

theorem protected_fork (target : Word) : ∃ source : Word,
    source.length = 6 * target.length ∧ AdjFrom none source ∧
    Steps source [] ∧ Steps source target :=
  ⟨encode none target, encode_length _ _, encode_adj _ _, encode_erase _ _, encode_keep _ _⟩

theorem protected_fork_length (n : Nat) (target : Word) (h : target.length = n) :
    ∃ source : Word, source.length = 6 * n ∧ AdjFrom none source ∧
      Steps source [] ∧ Steps source target := by
  obtain ⟨source, hl, ha, he, hk⟩ := protected_fork target
  exact ⟨source, by simpa [h] using hl, ha, he, hk⟩

theorem step_length {u v : Word} (h : Step u v) :
    u.length = v.length + 2 ∨ u.length = v.length + 3 := by
  cases h <;> simp [List.length_append] <;> omega

theorem steps_length {u v : Word} (h : Steps u v) : v.length ≤ u.length := by
  induction h with
  | refl => omega
  | tail s _ ih => have := step_length s; omega

theorem adj_suffix (p q : Word) (prev : Option Letter) :
    AdjFrom prev (p ++ q) → ∃ prev', AdjFrom prev' q := by
  induction p generalizing prev with
  | nil => intro h; exact ⟨prev, h⟩
  | cons x xs ih =>
    intro h
    exact ih (some x) h.2

theorem adj_no_pair (p q : Word) (x : Letter) :
    ¬ AdjFrom none (p ++ [x,x] ++ q) := by
  intro h
  obtain ⟨prev, hs⟩ := adj_suffix p ([x,x] ++ q) none (by simpa [List.append_assoc] using h)
  simp [AdjFrom] at hs

theorem protected_step_length {u v : Word} (h : AdjFrom none u) (s : Step u v) :
    u.length = v.length + 3 := by
  cases s with
  | pair p q x => exact False.elim (adj_no_pair p q x h)
  | sandwich p q x y hxy => simp [List.length_append]; omega

theorem small_steps_length {u v : Word} (h : Steps u v) (hu : u.length ≤ 2) :
    v.length = u.length ∨ (u.length = 2 ∧ v.length = 0) := by
  cases h with
  | refl => exact Or.inl rfl
  | tail s rest =>
    have hd := step_length s
    have hr := steps_length rest
    omega

theorem local_lower_bound (source : Word) (x : Letter)
    (adj : AdjFrom none source) (erase : Steps source []) (keep : Steps source [x]) :
    6 ≤ source.length := by
  by_cases hn : 6 ≤ source.length
  · exact hn
  have small : source.length < 6 := by omega
  cases erase with
  | refl =>
    have := steps_length keep
    simp at this
  | tail e es =>
    have he := protected_step_length adj e
    have hs : _ := small_steps_length es (by omega)
    have evenlen : source.length = 3 ∨ source.length = 5 := by simp at hs; omega
    cases keep with
    | refl => simp at evenlen
    | tail k ks =>
      have hk := protected_step_length adj k
      have ht : _ := small_steps_length ks (by omega)
      simp at ht
      omega

theorem local_six_is_sharp (x : Letter) : ∃ source : Word,
    source.length = 6 ∧ AdjFrom none source ∧ Steps source [] ∧ Steps source [x] := by
  obtain ⟨source, hl, ha, he, hk⟩ := protected_fork [x]
  exact ⟨source, by simpa using hl, ha, he, hk⟩

theorem local_encoder_lower_bound (encoder : Letter → Word)
    (adj : ∀ x, AdjFrom none (encoder x))
    (erase : ∀ x, Steps (encoder x) [])
    (keep : ∀ x, Steps (encoder x) [x]) :
    ∀ x, 6 ≤ (encoder x).length := by
  intro x
  exact local_lower_bound (encoder x) x (adj x) (erase x) (keep x)

end LeanProofs.Research.ProtectedEraser
