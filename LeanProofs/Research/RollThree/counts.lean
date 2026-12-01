import LeanProofs.Research.RollSpectrum.GuardCells
import LeanProofs.Research.RollSpectrum.Homometry

namespace RollThree

open RollSpectrum
open RollSpectrum.GuardCells (periodicStream periodicStream_periodic)

/-- A half turn interchanges the two letters at every site. -/
def Antipodal (m : Nat) (w : BinaryWord) : Prop := ∀ i, w (i + m) = !w i

theorem Antipodal.periodic {m w} (h : Antipodal m w) : CellPeriodic (2*m) w := by
  intro i
  rw [show i + 2*m = (i+m)+m by omega, h, h, Bool.not_not]

private def tripleOnes (n : Nat) (f g h : BinaryWord) : Nat :=
  sumSites n fun i => indicator (f i && g i && h i)

private def both (n : Nat) (f g : BinaryWord) : Nat :=
  sumSites n fun i => indicator (f i && g i)

/-- Inclusion-exclusion for a pattern and its bitwise complement. -/
private theorem complement_identity (n : Nat) (f g h : BinaryWord) :
    tripleOnes n f g h + tripleOnes n (fun i => !f i) (fun i => !g i) (fun i => !h i)
      + oneCount n f + oneCount n g + oneCount n h =
    n + both n f g + both n f h + both n g h := by
  unfold tripleOnes both oneCount
  induction n with
  | zero => rfl
  | succ n ih =>
    have atSite (a b c : Bool) :
        indicator (a && b && c) + indicator (!a && !b && !c) +
          indicator a + indicator b + indicator c =
        1 + indicator (a && b) + indicator (a && c) + indicator (b && c) := by
      cases a <;> cases b <;> cases c <;> decide
    have := atSite (f n) (g n) (h n)
    simp only [sumSites] at *
    omega

private theorem antipodal_sum {m : Nat} {f g : Nat → Nat}
    (hf : ∀ i, f (m+i) = g i) (hg : ∀ i, g (m+i) = f i) :
    sumSites (2*m) f = sumSites (2*m) g := by
  rw [sumSites_cells, sumSites_cells]
  simp only [sumSites, Nat.zero_add, Nat.zero_mul, Nat.one_mul, hf, hg]
  exact Nat.add_comm _ _

private theorem antipodal_formula {m : Nat} {w : BinaryWord} (hw : Antipodal m w)
    (a b c : Nat) :
    let f := fun i => w (i+a)
    let g := fun i => w (i+b)
    let h := fun i => w (i+c)
    let n := 2*m
    2 * tripleOnes n f g h + oneCount n f + oneCount n g + oneCount n h =
      n + both n f g + both n f h + both n g h := by
  dsimp only
  have sub (i k : Nat) : w (m+i+k) = !w (i+k) := by
    rw [show m+i+k = (i+k)+m by omega, hw]
  have halves := antipodal_sum (m := m)
    (f := fun i => indicator (w (i+a) && w (i+b) && w (i+c)))
    (g := fun i => indicator ((!w (i+a)) && (!w (i+b)) && (!w (i+c))))
    (by intro i; simp only [sub]) (by intro i; simp only [sub, Bool.not_not])
  have idn := complement_identity (2*m) (fun i => w (i+a)) (fun i => w (i+b)) (fun i => w (i+c))
  unfold tripleOnes at *
  dsimp only at *
  omega

private theorem tripleOnes_eq {m : Nat} {u v : BinaryWord}
    (hu : Antipodal m u) (hv : Antipodal m v) (hp : Homometric (2*m) u v)
    (a b c : Nat) :
    tripleOnes (2*m) (fun i => u (i+a)) (fun i => u (i+b)) (fun i => u (i+c)) =
    tripleOnes (2*m) (fun i => v (i+a)) (fun i => v (i+b)) (fun i => v (i+c)) := by
  have pair (r s : Nat) : both (2*m) (fun i => u (i+r)) (fun i => u (i+s)) =
      both (2*m) (fun i => v (i+r)) (fun i => v (i+s)) :=
    hp.shiftedProduct_eq hu.periodic hv.periodic r s
  have single (r : Nat) : oneCount (2*m) (fun i => u (i+r)) =
      oneCount (2*m) (fun i => v (i+r)) := by
    simpa only [both, oneCount, Bool.and_self] using pair r r
  have left := antipodal_formula hu a b c
  have right := antipodal_formula hv a b c
  dsimp only at left right
  rw [single, single, single, pair, pair, pair] at left
  omega

/-- Ordered pattern at offsets 0, a, b, as in the windows contract. -/
def coarseTripleCount (n : Nat) (w : BinaryWord) (a b : Nat) (x y z : Bool) : Nat :=
  Substitution.siteSum n fun i =>
    bif (w i == x) && (w ((i+a)%n) == y) && (w ((i+b)%n) == z) then 1 else 0

private theorem siteSum_eq_sumSites (n : Nat) (f : Nat → Nat) :
    Substitution.siteSum n f = sumSites n f := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + f n) ih

private def offset (m a : Nat) (x : Bool) := if x then a else a + m

private theorem coarseTriple_as_ones {m w} (hw : Antipodal m w) (a b : Nat) (x y z : Bool) :
    coarseTripleCount (2*m) w a b x y z = tripleOnes (2*m)
      (fun i => w (i + offset m 0 x)) (fun i => w (i + offset m a y))
      (fun i => w (i + offset m b z)) := by
  have matchBit (i k : Nat) (t : Bool) : (w (i+k) == t) = w (i + offset m k t) := by
    cases t with
    | false => simp [offset, ← Nat.add_assoc, hw (i+k)]
    | true => simp [offset]
  unfold coarseTripleCount tripleOnes
  rw [siteSum_eq_sumSites]
  apply sumSites_congr
  intro i _
  dsimp only
  rw [hw.periodic.at_mod, hw.periodic.at_mod, ← matchBit i 0 x, ← matchBit i a y, ← matchBit i b z]
  simp [indicator]

/-- On antipodal cycles the one-one correlations determine every ordered three-bit count. -/
theorem antipodal_tripleCounts_eq {m : Nat} {u v : BinaryWord}
    (hu : Antipodal m u) (hv : Antipodal m v) (hp : Homometric (2*m) u v)
    (a b : Nat) (x y z : Bool) :
    coarseTripleCount (2*m) u a b x y z = coarseTripleCount (2*m) v a b x y z := by
  rw [coarseTriple_as_ones hu, coarseTriple_as_ones hv]
  exact tripleOnes_eq hu hv hp _ _ _

/-- Time runs left to right in `000101001000111010110111`. -/
def quietSeed : List Bool :=
  [false, false, false, true, false, true,
   false, false, true, false, false, false,
   true, true, true, false, true, false,
   true, true, false, true, true, true]

/-- Time runs left to right in `010100110000101011001111`. -/
def growingSeed : List Bool :=
  [false, true, false, true, false, false,
   true, true, false, false, false, false,
   true, false, true, false, true, true,
   false, false, true, true, true, true]

private theorem seedAntipodal (w : BinaryWord) (hp : CellPeriodic 24 w)
    (hc : ∀ i : Fin 24, w (i.val+12) = !w i.val) : Antipodal 12 w := by
  intro i
  have h := hc ⟨i%24, Nat.mod_lt _ (by decide)⟩
  simpa only [← hp.at_mod (i%24 + 12), Nat.mod_add_mod, hp.at_mod] using h

abbrev quietStream := periodicStream false quietSeed
abbrev growingStream := periodicStream false growingSeed

theorem quietAntipodal : Antipodal 12 quietStream :=
  seedAntipodal _ (periodicStream_periodic false quietSeed) (by decide)

theorem growingAntipodal : Antipodal 12 growingStream :=
  seedAntipodal _ (periodicStream_periodic false growingSeed) (by decide)

theorem seedsHomometric : Homometric 24 quietStream growingStream :=
  (homometric_iff_table_eq quietAntipodal.periodic growingAntipodal.periodic).2 (by decide)

theorem seeds_tripleCounts_eq (a b : Nat) (x y z : Bool) :
    coarseTripleCount 24 quietStream a b x y z = coarseTripleCount 24 growingStream a b x y z :=
  antipodal_tripleCounts_eq quietAntipodal growingAntipodal seedsHomometric a b x y z

def coarseFourCount (n : Nat) (w : BinaryWord) (a b c : Nat) (x y z t : Bool) : Nat :=
  Substitution.siteSum n fun i =>
    bif (w i == x) && (w ((i+a)%n) == y) && (w ((i+b)%n) == z) && (w ((i+c)%n) == t)
    then 1 else 0

theorem seeds_four_V :
    coarseFourCount 24 quietStream 1 2 3 true true true true = 0 ∧
    coarseFourCount 24 growingStream 1 2 3 true true true true = 1 := by decide

end RollThree
