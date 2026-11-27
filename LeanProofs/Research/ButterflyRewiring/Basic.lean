import Std

namespace ButterflyRewiring

/-- Neighborhood of a labeled right vertex among the four left vertices. -/
inductive Kind where
  | ab | cd | ac | bd | ad | bc
  deriving DecidableEq, Repr, Inhabited

def Kind.opposite : Kind → Kind
  | .ab => .cd
  | .cd => .ab
  | .ac => .bd
  | .bd => .ac
  | .ad => .bc
  | .bc => .ad

def Kind.cost (x y : Kind) : Nat :=
  if x = y then 0 else if x.opposite = y then 2 else 1

/-- Edges removed at corresponding labels. Graph moves require equal lengths. -/
def removed : List Kind → List Kind → Nat
  | x :: xs, y :: ys => x.cost y + removed xs ys
  | _, _ => 0

inductive Path {α : Type} (r : α → α → Prop) : α → α → Prop where
  | refl (x) : Path r x x
  | tail {x y z} : Path r x y → r y z → Path r x z

theorem Path.trans {α : Type} {r : α → α → Prop} {x y z : α}
    (p : Path r x y) (q : Path r y z) : Path r x z := by
  induction q with
  | refl => exact p
  | tail _ h ih => exact .tail ih h

theorem Path.map {α : Type} {r s : α → α → Prop} {x y : α}
    (p : Path r x y) (h : ∀ {a b}, r a b → s a b) : Path s x y := by
  induction p with
  | refl => exact .refl _
  | tail _ e ih => exact .tail ih (h e)

structure Triple where
  a : Nat
  b : Nat
  c : Nat
  deriving DecidableEq, Repr

def Triple.total (t : Triple) := t.a + t.b + t.c

def Triple.energy (t : Triple) := t.a*t.a + t.b*t.b + t.c*t.c

def Triple.count (t : Triple) : Kind → Nat
  | .ab | .cd => t.a
  | .ac | .bd => t.b
  | .ad | .bc => t.c

def Triple.dist (s t : Triple) :=
  (s.a - t.a + (t.a - s.a)) + (s.b - t.b + (t.b - s.b)) +
    (s.c - t.c + (t.c - s.c))

def Realizes (w : List Kind) (t : Triple) := ∀ e, w.count e = t.count e

def Spectral (d e : Nat) (t : Triple) := t.total = d ∧ t.energy = e

def QuotConnected (d e q : Nat) := ∀ s t, Spectral d e s → Spectral d e t →
  Path (fun x y => Spectral d e y ∧ x.dist y ≤ q) s t

end ButterflyRewiring
