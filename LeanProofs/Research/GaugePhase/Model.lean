import LeanProofs.Research.GaugePhase.Graph

namespace LeanProofs.GaugePhase

abbrev Displ (m : Nat) := Cells m → Rat

def dot (metric : Displ m) (u v : Displ m) : Rat := total fun j => metric j * u j * v j

def normSq (metric : Displ m) (u : Displ m) : Rat := dot metric u u

def vadd (u v : Displ m) : Displ m := fun j => u j + v j

def vsub (u v : Displ m) : Displ m := fun j => u j - v j

def vmul (t : Rat) (u : Displ m) : Displ m := fun j => t * u j

def vsum (u : Cells n → Displ m) : Displ m := fun j => total fun i => u i j

/-- The intact energy metric is diagonal in the chosen work coordinates.
Zero-weight coordinates can be discarded without changing the energy. -/
structure Elastic (G : Graph n) (m : Nat) (α ρ : Rat) where
  metric : Displ m
  metric_nonneg : ∀ j, 0 ≤ metric j
  mode : Cells n → Displ m
  scale : Cells n → Rat
  scale_pos : ∀ i, 0 < scale i
  leverage : ∀ i, normSq metric (mode i) = α * scale i
  orthogonal : ∀ i j, i ≠ j → G.adj i j = false → dot metric (mode i) (mode j) = 0
  reserve : ∀ y, total (fun i => dot metric (mode i) y * dot metric (mode i) y / scale i) ≤
    ρ * normSq metric y

def Elastic.sensitivity {G : Graph n} (E : Elastic G m α ρ) (i : Cells n) (y : Displ m) : Rat :=
  dot E.metric (E.mode i) y * dot E.metric (E.mode i) y / E.scale i

def Elastic.lossEnergy {G : Graph n} (E : Elastic G m α ρ) (x : Loss n) (y : Displ m) : Rat :=
  total fun i => x i * E.sensitivity i y

def Elastic.trial {G : Graph n} (E : Elastic G m α ρ) (f : Displ m) (x : Loss n) (y : Displ m) : Rat :=
  2 * dot E.metric f y - normSq E.metric y + E.lossEnergy x y

/-- The robust static serviceability test at a work limit. Equilibrium work,
when equilibrium exists, is the supremum of the trial expression. -/
def FullPass (G : Graph n) (E : Elastic G m α ρ) (f : Displ m) (limit : Rat) : Prop :=
  ∀ x, G.Feasible x → ∀ y, E.trial f x y ≤ limit

def BinaryPass (G : Graph n) (E : Elastic G m α ρ) (f : Displ m) (limit : Rat) : Prop :=
  ∀ s, G.Independent s → ∀ y, E.trial f s.loss y ≤ limit

end LeanProofs.GaugePhase
