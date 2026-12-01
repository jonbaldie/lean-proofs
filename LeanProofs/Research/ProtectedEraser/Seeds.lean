import LeanProofs.Research.ProtectedEraser.Pairs
import LeanProofs.Research.UniversalEraser.Finite

namespace LeanProofs.Research.ProtectedEraser

open LeanProofs.Results.EraserFork
open LeanProofs.Research.UniversalEraser (reaches reaches_iff)

private def relabel (x y z : Letter) : Letter → Letter
  | .a => x
  | .b => y
  | .c => z

open Letter in
private def permutations : List (Letter → Letter) :=
  [relabel a b c, relabel a c b, relabel b a c, relabel b c a, relabel c a b, relabel c b a]

open Letter in
private def table3 : List (Word × Word) :=
  [([a,a,b], [a,b,a,b,a,b]),
   ([a,b,a], [a,b,a]),
   ([a,b,b], [a,b,a,b,a,b]),
   ([a,b,c], [a,b,a,c,a,c])]

open Letter in
private def table4 : List (Word × Word) :=
  [([a,a,a,b], [a,b,a,b,a,b,a,b,a,b]),
   ([a,a,b,a], [a,b,a,b,a,b,a]),
   ([a,a,b,b], [a,b,a,b,a,b,a,b,a,b]),
   ([a,a,b,c], [a,b,a,c,a,b,a,b,c]),
   ([a,b,a,a], [a,b,a,b,a,b,a]),
   ([a,b,a,b], [a,b,a,b,a,b,a]),
   ([a,b,a,c], [a,b,a,c,a,b,a]),
   ([a,b,b,a], [a,b,a,b,a,b,a]),
   ([a,b,b,b], [a,b,a,b,a,b,a,b,a,b]),
   ([a,b,b,c], [a,b,a,c,a,c,a,b,c]),
   ([a,b,c,a], [a,b,c,b,c,b,a]),
   ([a,b,c,b], [a,b,a,b,a,b,a,c,b]),
   ([a,b,c,c], [a,b,c,a,c,a,c,a,c])]

private def seed (table : List (Word × Word)) (t : Word) : Word :=
  ((table.flatMap fun (v, s) => permutations.map fun f => (v.map f, s.map f)).lookup t).getD []

private def adjDecision (p : Option Letter) : (w : Word) → Decidable (AdjFrom p w)
  | [] => isTrue trivial
  | x :: xs =>
    letI := adjDecision (some x) xs
    inferInstanceAs (Decidable ((p = none ∨ p ≠ some x) ∧ AdjFrom (some x) xs))

private instance (p : Option Letter) (w : Word) : Decidable (AdjFrom p w) := adjDecision p w

private def checked (s t : Word) (budget : Nat) : Prop :=
  s.length ≤ budget ∧ AdjFrom none s ∧ reaches s t = true ∧ reaches s [] = true

private instance (s t : Word) (budget : Nat) : Decidable (checked s t budget) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

private theorem checked_fits {s t : Word} {budget : Nat} (h : checked s t budget) : Fits t budget :=
  ⟨s, h.1, h.2.1, reaches_iff.mp h.2.2.1, reaches_iff.mp h.2.2.2⟩

set_option maxRecDepth 2048 in
set_option maxHeartbeats 0 in
private theorem seed3 (x y z : Letter) (hc : ¬ Constant [x,y,z]) : Fits [x,y,z] 6 := by
  have no (v : Letter) : ¬ ¬ Constant [v,v,v] := fun h => h ⟨v, by simp⟩
  apply checked_fits (s := seed table3 [x,y,z])
  cases x <;> cases y <;> cases z <;>
    first | exact (no _ hc).elim | decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 0 in
private theorem seed4 (x y z w : Letter) (hc : ¬ Constant [x,y,z,w]) : Fits [x,y,z,w] 10 := by
  have no (v : Letter) : ¬ ¬ Constant [v,v,v,v] := fun h => h ⟨v, by simp⟩
  apply checked_fits (s := seed table4 [x,y,z,w])
  cases x <;> cases y <;> cases z <;> cases w <;>
    first | exact (no _ hc).elim | decide +kernel

theorem short_nonconstant_fits {t : Word} (hc : ¬ Constant t)
    (ge : 3 ≤ t.length) (le : t.length ≤ 4) : Fits t (4 * t.length - 6) := by
  match t with
  | [x,y,z] => exact seed3 x y z hc
  | [x,y,z,w] => exact seed4 x y z w hc
  | [] | [_] | [_,_] | _ :: _ :: _ :: _ :: _ :: _ => simp at ge le <;> omega

end LeanProofs.Research.ProtectedEraser
