import Lean

namespace LeanProofs.Results.EraserFork

inductive Letter where | a | b | c deriving DecidableEq, Repr
abbrev Word := List Letter

inductive Step : Word → Word → Prop
  | pair (p q : Word) (x : Letter) : Step (p ++ [x,x] ++ q) (p ++ q)
  | sandwich (p q : Word) (x y : Letter) (h : x ≠ y) :
      Step (p ++ [x,y,x] ++ q) (p ++ q)

inductive Steps : Word → Word → Prop
  | refl (w) : Steps w w
  | tail {u v w} : Step u v → Steps v w → Steps u w

theorem Steps.trans {u v w : Word} (h : Steps u v) (k : Steps v w) : Steps u w := by
  induction h with
  | refl => exact k
  | tail h _ ih => exact .tail h (ih k)

theorem Steps.context (p q : Word) {u v : Word} (h : Steps u v) :
    Steps (p ++ u ++ q) (p ++ v ++ q) := by
  induction h with
  | refl => exact .refl _
  | tail h _ ih =>
    apply Steps.tail _ ih
    cases h with
    | pair a b x => simpa [List.append_assoc] using Step.pair (p ++ a) (b ++ q) x
    | sandwich a b x y h => simpa [List.append_assoc] using Step.sandwich (p ++ a) (b ++ q) x y h

def other : Letter → Letter
  | .a => .b | .b => .c | .c => .a

theorem other_ne (x : Letter) : other x ≠ x := by cases x <;> decide

def gadget (x : Letter) : Word := [other x, other x, x, other x, other x]
def expand (w : Word) : Word := w.flatMap gadget

theorem gadget_keep (x : Letter) : Steps (gadget x) [x] := by
  apply Steps.tail (Step.pair [] [x, other x, other x] (other x))
  exact Steps.tail (Step.pair [x] [] (other x)) (Steps.refl _)

theorem gadget_erase (x : Letter) : Steps (gadget x) [] := by
  apply Steps.tail (Step.sandwich [other x] [other x] (other x) x (other_ne x))
  exact Steps.tail (Step.pair [] [] (other x)) (Steps.refl _)

theorem expand_keep (w : Word) : Steps (expand w) w := by
  induction w with
  | nil => exact .refl _
  | cons x xs ih =>
    simp only [expand, List.flatMap_cons]
    exact (Steps.context [] (expand xs) (gadget_keep x)).trans (by simpa using Steps.context [x] [] ih)

theorem expand_erase (w : Word) : Steps (expand w) [] := by
  induction w with
  | nil => exact .refl _
  | cons x xs ih =>
    simp only [expand, List.flatMap_cons]
    exact (Steps.context [] (expand xs) (gadget_erase x)).trans (by simpa using ih)

/-- Every target has an input that can reduce either to the target or to nothing. -/
theorem arbitrary_target_fork (target : Word) : ∃ input, Steps input [] ∧ Steps input target :=
  ⟨expand target, expand_erase target, expand_keep target⟩

def Good : Word → Prop
  | [] => True
  | [_] => True
  | [x,y] => x ≠ y
  | x :: y :: z :: rest => x ≠ y ∧ x ≠ z ∧ Good (y :: z :: rest)

theorem good_tail (x : Letter) (w : Word) : Good (x :: w) → Good w := by
  cases w with
  | nil => simp [Good]
  | cons y ys => cases ys <;> simp [Good]

theorem good_suffix (p w : Word) : Good (p ++ w) → Good w := by
  induction p with
  | nil => simp
  | cons x xs ih => exact fun h => ih (good_tail x _ h)

theorem good_no_step (w : Word) (h : Good w) : ∀ v, ¬ Step w v := by
  intro v step
  cases step with
  | pair p q x =>
    have g := good_suffix p ([x,x] ++ q) (by simpa [List.append_assoc] using h)
    cases q <;> simp [Good] at g
  | sandwich p q x y hxy =>
    have g := good_suffix p ([x,y,x] ++ q) (by simpa [List.append_assoc] using h)
    simp [Good] at g

def cycle : Nat → Word
  | 0 => []
  | n+1 => [.a,.b,.c] ++ cycle n

theorem cycle_good (n : Nat) : Good (cycle n) := by
  induction n with
  | zero => simp [cycle, Good]
  | succ n ih =>
    cases n with
    | zero => simp [cycle, Good]
    | succ n =>
      simp only [cycle, List.cons_append, List.nil_append, Good] at ih ⊢
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, ih⟩

theorem cycle_length (n : Nat) : (cycle n).length = 3*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cycle, ih, Nat.mul_succ]

theorem unbounded_fork (n : Nat) : ∃ input output : Word,
    Steps input [] ∧ Steps input output ∧ (∀ v, ¬ Step output v) ∧ output.length = 3*n := by
  obtain ⟨input, erase, keep⟩ := arbitrary_target_fork (cycle n)
  exact ⟨input, cycle n, erase, keep, good_no_step _ (cycle_good n), cycle_length n⟩

end LeanProofs.Results.EraserFork
