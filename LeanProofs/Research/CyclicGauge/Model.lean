import Std

namespace LeanProofs.CyclicGauge

open Lean.Grind Std

/-- One upper bound on an oriented arc (reverse the arc to encode a lower bound). -/
structure Gauge (n : Nat) where
  src : Fin n
  dst : Fin n
  turn : Int
  cap : Int
  step_lo : -(n : Int) < (dst.val : Int) - (src.val : Int) + (n : Int) * turn
  step_hi : (dst.val : Int) - (src.val : Int) + (n : Int) * turn < (n : Int)

/-- Prefix losses at the cuts of a ring, and its unobserved total loss. -/
structure Frame (n : Nat) where
  p : Fin n → Rat
  total : Rat

variable {n : Nat}

def Frame.zero : Frame n := ⟨fun _ => 0, 0⟩

def Frame.neg (x : Frame n) : Frame n := ⟨fun i => -x.p i, -x.total⟩

def Frame.move (x d : Frame n) (s : Rat) : Frame n :=
  ⟨fun i => x.p i + s * d.p i, x.total + s * d.total⟩

def Gauge.read (g : Gauge n) (x : Frame n) : Rat :=
  x.p g.dst - x.p g.src + (g.turn : Rat) * x.total

theorem Gauge.read_move (g : Gauge n) (x d : Frame n) (s : Rat) :
    g.read (x.move d s) = g.read x + s * g.read d := by
  unfold Gauge.read Frame.move
  dsimp only
  grind

theorem Gauge.read_neg (g : Gauge n) (d : Frame n) : g.read d.neg = -g.read d := by
  unfold Gauge.read Frame.neg
  dsimp only
  grind

def Feasible (a : Fin n) (s : List (Gauge n)) (x : Frame n) : Prop :=
  x.p a = 0 ∧ ∀ g ∈ s, g.read x ≤ (g.cap : Rat)

/-- No nonzero direction can keep all currently tight readings unchanged. -/
def Pinned (a : Fin n) (s : List (Gauge n)) (x : Frame n) : Prop :=
  ∀ d : Frame n, d.p a = 0 →
    (∀ g ∈ s, g.read x = (g.cap : Rat) → g.read d = 0) → d = Frame.zero

/-- Every nonzero anchored direction must increase at least one reading. -/
def Trapped (a : Fin n) (s : List (Gauge n)) : Prop :=
  ∀ d : Frame n, d.p a = 0 → (∀ g ∈ s, g.read d ≤ 0) → d = Frame.zero

/-- The score at a point on a chord cannot exceed both endpoint scores. -/
def NoPeak (a : Fin n) (s : List (Gauge n)) (score : Frame n → Rat) : Prop :=
  ∀ x d : Frame n, ∀ l r : Rat, 0 < l → 0 < r →
    Feasible a s (x.move d.neg l) → Feasible a s (x.move d r) →
    score x ≤ score (x.move d.neg l) ∨ score x ≤ score (x.move d r)

end LeanProofs.CyclicGauge
