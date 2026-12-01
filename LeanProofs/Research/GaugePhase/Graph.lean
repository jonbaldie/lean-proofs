import Std

namespace LeanProofs.GaugePhase

abbrev Cells (n : Nat) := Fin n
abbrev Loss (n : Nat) := Cells n → Rat
abbrev Pattern (n : Nat) := Cells n → Bool

def sum (xs : List ι) (f : ι → Rat) : Rat := (xs.map f).sum

def total (f : Cells n → Rat) : Rat := sum (List.finRange n) f

structure Graph (n : Nat) where
  adj : Cells n → Cells n → Bool
  symm : ∀ i j, adj i j = adj j i
  loopless : ∀ i, adj i i = false

def Graph.Independent (G : Graph n) (s : Pattern n) : Prop :=
  ∀ i j, G.adj i j = true → s i = true → s j = true → False

def Graph.Feasible (G : Graph n) (x : Loss n) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ (∀ i j, G.adj i j = true → x i + x j ≤ 1)

def Pattern.loss (s : Pattern n) : Loss n := fun i => if s i then 1 else 0

def weight (w : Cells n → Rat) (s : Pattern n) : Rat := total fun i => (s.loss i) * w i

abbrev Lottery (n : Nat) := List (Pattern n × Rat)

def Lottery.mass (μ : Lottery n) : Rat := sum μ Prod.snd

def Lottery.marginal (μ : Lottery n) (i : Cells n) : Rat := sum μ fun e => e.2 * e.1.loss i

structure ColoringWitness (G : Graph n) (p : Rat) where
  lottery : Lottery n
  valid : ∀ e ∈ lottery, G.Independent e.1 ∧ 0 ≤ e.2
  mass : lottery.mass = 1
  marginal : ∀ i, lottery.marginal i = p

structure WeightWitness (G : Graph n) (p : Rat) where
  weights : Cells n → Rat
  nonnegative : ∀ i, 0 ≤ weights i
  mass : total weights = 1
  bound : ∀ s, G.Independent s → weight weights s ≤ p

end LeanProofs.GaugePhase
