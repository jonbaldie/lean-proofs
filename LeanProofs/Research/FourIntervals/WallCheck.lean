import LeanProofs.Research.FourIntervals.Length
import LeanProofs.Research.FourIntervals.Subdivision

namespace FourIntervals

abbrev Matrix := List Row

def matrixCone (m : Matrix) : Cone := fun r k => (m.getD r.val []).getD k 0

def six (f : Nat → α) : List α := [f 0, f 1, f 2, f 3, f 4, f 5]

def sample (c : Cone) : Matrix := List.ofFn fun r => six (c r)

def cut (m : Matrix) (i j p q : Nat) : Matrix := sample (child (matrixCone m) i j p q)

def wallLeaf (m : Matrix) : Bool :=
  nonposLeaf (m.getD 0 []) (m.getD 1 []) (m.getD 2 []) (m.getD 3 [])
    (m.getD 4 []) (m.getD 5 []) (m.getD 6 [])

def legal (i j p q : Nat) : Bool :=
  decide (i < 6 ∧ j < 6 ∧ i ≠ j ∧ 0 < p ∧ 0 < q)

inductive Checked : Matrix → Prop where
  | leaf {m} : wallLeaf m = true → Checked m
  | fork {m i j p q} : legal i j p q = true →
      Checked (cut m i j p q) → Checked (cut m j i q p) → Checked m

inductive Tree where
  | leaf
  | fork (i j p q : Nat) (left right : Tree)

def Tree.test : Tree → Matrix → Bool
  | .leaf, m => wallLeaf m
  | .fork i j p q left right, m =>
    legal i j p q && left.test (cut m i j p q) && right.test (cut m j i q p)

theorem Tree.checked (t : Tree) (m : Matrix) (h : t.test m = true) : Checked m := by
  induction t generalizing m with
  | leaf => exact .leaf h
  | fork i j p q l r il ir =>
    simp only [Tree.test, Bool.and_eq_true] at h
    exact .fork h.1.1 (il _ h.1.2) (ir _ h.2)

end FourIntervals
