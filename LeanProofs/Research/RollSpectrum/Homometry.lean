import Std

namespace RollSpectrum

abbrev BinaryWord := Nat → Bool

def CellPeriodic (n : Nat) (w : BinaryWord) : Prop :=
  ∀ i, w (i + n) = w i

def wordOfList (cells : List Bool) : BinaryWord :=
  fun i => cells[i % cells.length]?.getD false

theorem wordOfList_periodic (cells : List Bool) : CellPeriodic cells.length (wordOfList cells) := by
  intro i
  simp [wordOfList]

theorem CellPeriodic.add_mul {n : Nat} {w : BinaryWord} (h : CellPeriodic n w)
    (i q : Nat) : w (i + n * q) = w i := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, h, ih]

theorem CellPeriodic.at_mod {n : Nat} {w : BinaryWord} (h : CellPeriodic n w)
    (i : Nat) : w (i % n) = w i := by
  simpa only [Nat.mod_add_div] using (h.add_mul (i % n) (i / n)).symm

def indicator (b : Bool) : Nat := if b then 1 else 0

/-- Sum over sites 0 through n - 1. -/
def sumSites (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | m + 1 => sumSites m f + f m

theorem sumSites_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i = g i) :
    sumSites n f = sumSites n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumSites, sumSites, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem sumSites_append (m n : Nat) (f : Nat → Nat) :
    sumSites (m + n) f = sumSites m f + sumSites n (fun i => f (m + i)) := by
  induction n with
  | zero => simp [sumSites]
  | succ n ih =>
    change sumSites (m + n) f + f (m + n) =
      sumSites m f + (sumSites n (fun i => f (m + i)) + f (m + n))
    rw [ih, Nat.add_assoc]

theorem sumSites_cells (n d : Nat) (f : Nat → Nat) :
    sumSites (n * d) f = sumSites n (fun i => sumSites d (fun r => f (i * d + r))) := by
  induction n with
  | zero => simp [sumSites]
  | succ n ih => rw [Nat.succ_mul, sumSites_append, ih, sumSites]

private theorem sumSites_zero (n : Nat) : sumSites n (fun _ => 0) = 0 := by
  induction n <;> simp_all [sumSites]

theorem sumSites_shift_one (n : Nat) (f : Nat → Nat) (h : f n = f 0) :
    sumSites n (fun i => f (i + 1)) = sumSites n f := by
  have first := sumSites_append 1 n f
  have last := sumSites_append n 1 f
  rw [Nat.add_comm 1 n] at first
  simp only [sumSites, Nat.zero_add, Nat.add_zero, Nat.add_comm 1, h] at first last
  omega

private theorem sumSites_shift {n : Nat} (f : Nat → Nat) (h : ∀ i, f (i + n) = f i) (a : Nat) :
    sumSites n (fun i => f (i + a)) = sumSites n f := by
  induction a with
  | zero => simp
  | succ a ih =>
    calc
      sumSites n (fun i => f (i + (a + 1))) =
          sumSites n (fun i => f ((i + 1) + a)) := by
        apply sumSites_congr
        intro i _
        rw [show i + (a + 1) = i + 1 + a by omega]
      _ = sumSites n (fun i => f (i + a)) := by
        exact sumSites_shift_one n (fun i => f (i + a))
          (by simpa only [Nat.zero_add, Nat.add_comm n] using h a)
      _ = sumSites n f := ih

private theorem sumSites_le {n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i ≤ g i) :
    sumSites n f ≤ sumSites n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

private theorem sumSites_eq_pointwise {n : Nat} {f g : Nat → Nat}
    (hle : ∀ i < n, f i ≤ g i) (heq : sumSites n f = sumSites n g) :
    ∀ i < n, f i = g i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have prefixLe (i : Nat) (hi : i < n) : f i ≤ g i := hle i (by omega)
    have tailLe := hle n (by omega)
    have totalLe := sumSites_le prefixLe
    change sumSites n f + f n = sumSites n g + g n at heq
    intro i hi
    by_cases hl : i < n
    · exact ih prefixLe (by omega) i hl
    · have eq : i = n := by omega
      subst i
      omega

def oneCount (n : Nat) (w : BinaryWord) : Nat := sumSites n (fun i => indicator (w i))

def naturalCorrelation (n : Nat) (w : BinaryWord) (lag : Nat) : Nat :=
  sumSites n (fun i => indicator (w i && w (i + lag)))

/-- Integer lags use their Euclidean residue modulo the declared period. -/
def correlation (n : Nat) (w : BinaryWord) (lag : Int) : Nat :=
  naturalCorrelation n w (lag % (n : Int)).toNat

def Homometric (n : Nat) (u v : BinaryWord) : Prop :=
  ∀ lag : Int, correlation n u lag = correlation n v lag

theorem correlation_ofNat {n : Nat} {w : BinaryWord} (h : CellPeriodic n w) (lag : Nat) :
    correlation n w (lag : Int) = naturalCorrelation n w lag := by
  simp only [correlation, ← Int.natCast_emod, Int.toNat_natCast, naturalCorrelation]
  apply sumSites_congr
  intro i _
  rw [← h.at_mod (i + lag % n), Nat.add_mod_mod, h.at_mod]

theorem correlation_zero (n : Nat) (w : BinaryWord) : correlation n w 0 = oneCount n w := by
  simp [correlation, naturalCorrelation, oneCount]

theorem Homometric.oneCount_eq {n : Nat} {u v : BinaryWord} (h : Homometric n u v) :
    oneCount n u = oneCount n v := by
  simpa only [correlation_zero] using h 0

theorem periodic_iff_naturalCorrelation_eq_oneCount {n : Nat} {w : BinaryWord}
    (hn : 0 < n) (hw : CellPeriodic n w) (lag : Nat) :
    CellPeriodic lag w ↔ naturalCorrelation n w lag = oneCount n w := by
  constructor
  · intro h
    unfold naturalCorrelation oneCount
    apply sumSites_congr
    intro i _
    rw [h i, Bool.and_self]
  · intro h
    let both := fun i => indicator (w i && w (i + lag))
    let left := fun i => indicator (w i)
    let right := fun i => indicator (w (i + lag))
    have leftLe (i : Nat) (_ : i < n) : both i ≤ left i := by
      simp only [both, left]
      cases w i <;> cases w (i + lag) <;> decide
    have rightLe (i : Nat) (_ : i < n) : both i ≤ right i := by
      simp only [both, right]
      cases w i <;> cases w (i + lag) <;> decide
    have shiftEq : sumSites n right = oneCount n w :=
      sumSites_shift left (fun i => congrArg indicator (hw i)) lag
    have eqOnPeriod (i : Nat) (hi : i < n) : w (i + lag) = w i := by
      have l := sumSites_eq_pointwise (f := both) (g := left) leftLe h i hi
      have r := sumSites_eq_pointwise (f := both) (g := right) rightLe (h.trans shiftEq.symm) i hi
      have eq := r.symm.trans l
      change indicator (w (i + lag)) = indicator (w i) at eq
      cases ha : w (i + lag) <;> cases hb : w i <;> simp_all [indicator]
    intro i
    rw [← hw.at_mod (i + lag), ← Nat.mod_add_mod, hw.at_mod,
      eqOnPeriod _ (Nat.mod_lt i hn), hw.at_mod]

theorem Homometric.periodic_iff {n : Nat} {u v : BinaryWord}
    (h : Homometric n u v) (hn : 0 < n)
    (hu : CellPeriodic n u) (hv : CellPeriodic n v) (lag : Nat) :
    CellPeriodic lag u ↔ CellPeriodic lag v := by
  rw [periodic_iff_naturalCorrelation_eq_oneCount hn hu,
    periodic_iff_naturalCorrelation_eq_oneCount hn hv,
    ← correlation_ofNat hu, ← correlation_ofNat hv, h _, h.oneCount_eq]

theorem Homometric.shiftedProduct_eq {n : Nat} {u v : BinaryWord} (h : Homometric n u v)
    (hu : CellPeriodic n u) (hv : CellPeriodic n v) (a b : Nat) :
    sumSites n (fun i => indicator (u (i + a) && u (i + b))) =
      sumSites n (fun i => indicator (v (i + a) && v (i + b))) := by
  have ordered {w : BinaryWord} (hw : CellPeriodic n w) (x y : Nat) (hxy : x ≤ y) :
      sumSites n (fun i => indicator (w (i + x) && w (i + y))) =
        naturalCorrelation n w (y - x) := by
    let f := fun i => indicator (w i && w (i + (y - x)))
    have hf (i : Nat) : f (i + n) = f i := by
      dsimp [f]
      rw [show i + n + (y - x) = i + (y - x) + n by omega, hw i, hw (i + (y - x))]
    have hs := sumSites_shift f hf x
    simpa only [f, Nat.add_assoc, Nat.add_sub_of_le hxy, naturalCorrelation] using hs
  have orderedEq (x y : Nat) (hxy : x ≤ y) :
      sumSites n (fun i => indicator (u (i + x) && u (i + y))) =
        sumSites n (fun i => indicator (v (i + x) && v (i + y))) := by
    rw [ordered hu x y hxy, ordered hv x y hxy, ← correlation_ofNat hu, ← correlation_ofNat hv]
    exact h _
  by_cases hab : a ≤ b
  · exact orderedEq a b hab
  · simpa only [Bool.and_comm] using orderedEq b a (Nat.le_of_not_ge hab)

def correlationTable (n : Nat) (w : BinaryWord) : List Nat :=
  (List.range n).map (naturalCorrelation n w)

theorem homometric_iff_table_eq {n : Nat} {u v : BinaryWord}
    (hu : CellPeriodic n u) (hv : CellPeriodic n v) :
    Homometric n u v ↔ correlationTable n u = correlationTable n v := by
  cases n with
  | zero => simp [Homometric, correlation, naturalCorrelation, sumSites, correlationTable]
  | succ n =>
    constructor
    · intro h
      unfold correlationTable
      apply List.map_congr_left
      intro lag _
      rw [← correlation_ofNat hu, ← correlation_ofNat hv]
      exact h lag
    · intro h lag
      let r := (lag % ((n + 1 : Nat) : Int)).toNat
      have hp : (0 : Int) < ((n + 1 : Nat) : Int) := by omega
      have hr : r < n + 1 :=
        (Int.toNat_lt (Int.emod_nonneg lag (Int.ne_of_gt hp))).mpr (Int.emod_lt_of_pos lag hp)
      have entry := congrArg (fun table : List Nat => table[r]?) h
      change (correlationTable (n + 1) u)[r]? = (correlationTable (n + 1) v)[r]? at entry
      simp only [correlationTable, List.getElem?_map, List.getElem?_range hr, Option.map_some,
        Option.some.injEq] at entry
      exact entry

def baseUCells : List Bool := [true, true, false, true, true, false, false, false]

def baseVCells : List Bool := [true, true, true, false, false, true, false, false]

abbrev baseU : BinaryWord := wordOfList baseUCells

abbrev baseV : BinaryWord := wordOfList baseVCells

theorem baseU_periodic : CellPeriodic 8 baseU := wordOfList_periodic baseUCells

theorem baseV_periodic : CellPeriodic 8 baseV := wordOfList_periodic baseVCells

theorem baseU_correlationTable : correlationTable 8 baseU = [4, 2, 1, 2, 2, 2, 1, 2] := by
  decide

theorem baseV_correlationTable : correlationTable 8 baseV = [4, 2, 1, 2, 2, 2, 1, 2] := by
  decide

theorem base_homometric : Homometric 8 baseU baseV :=
  (homometric_iff_table_eq baseU_periodic baseV_periodic).2
    (baseU_correlationTable.trans baseV_correlationTable.symm)

def inflate (d : Nat) (w : BinaryWord) : BinaryWord :=
  fun i => if i % d = 0 then w (i / d) else false

theorem inflate_at (d : Nat) (w : BinaryWord) (hd : 0 < d) (i t : Nat) :
    inflate d w (i * d + t) = if t % d = 0 then w (i + t / d) else false := by
  simp [inflate, Nat.mul_add_div hd, Nat.mul_comm i d]

theorem inflate_periodic {n d : Nat} {w : BinaryWord} (h : CellPeriodic n w) :
    CellPeriodic (n * d) (inflate d w) := by
  intro i
  cases d with
  | zero => simp
  | succ d =>
    rw [Nat.add_comm i, inflate_at _ _ (Nat.succ_pos d)]
    have hs := h (i / (d + 1))
    simp only [inflate, Nat.add_comm n, hs]

private theorem sumSites_only_zero {d : Nat} (hd : 0 < d) (f : Nat → Nat)
    (h : ∀ r, 0 < r → r < d → f r = 0) : sumSites d f = f 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  change sumSites (m + 1) f = f 0
  rw [Nat.add_comm m 1, sumSites_append]
  have rest : sumSites m (fun r => f (1 + r)) = 0 := by
    rw [← sumSites_zero m]
    exact sumSites_congr (fun r hr => h (1 + r) (by omega) (by omega))
  simp [sumSites, rest]

theorem naturalCorrelation_inflate (n d : Nat) (w : BinaryWord) (hd : 0 < d) (lag : Nat) :
    naturalCorrelation (n * d) (inflate d w) lag =
      if lag % d = 0 then naturalCorrelation n w (lag / d) else 0 := by
  unfold naturalCorrelation
  rw [sumSites_cells]
  have within (i : Nat) :
      sumSites d (fun r => indicator (inflate d w (i * d + r) &&
        inflate d w (i * d + r + lag))) =
      if lag % d = 0 then indicator (w i && w (i + lag / d)) else 0 := by
    rw [sumSites_only_zero hd]
    · have pulse : inflate d w (i * d) = w i := by
        simpa only [Nat.add_zero, Nat.zero_mod, Nat.zero_div, ite_true] using
          inflate_at d w hd i 0
      rw [Nat.add_zero, pulse, inflate_at _ _ hd]
      split <;> simp [indicator]
    · intro r hr hrd
      simp [inflate_at _ _ hd, Nat.mod_eq_of_lt hrd, Nat.ne_of_gt hr, indicator]
  have perCell := sumSites_congr (n := n) (fun i _ => within i)
  rw [perCell]
  split <;> simp_all [sumSites_zero]

theorem oneCount_inflate (n d : Nat) (w : BinaryWord) (hd : 0 < d) :
    oneCount (n * d) (inflate d w) = oneCount n w := by
  simpa [naturalCorrelation, oneCount] using naturalCorrelation_inflate n d w hd 0

theorem inflate_homometric {n d : Nat} {u v : BinaryWord}
    (hu : CellPeriodic n u) (hv : CellPeriodic n v) (h : Homometric n u v) :
    Homometric (n * d) (inflate d u) (inflate d v) := by
  intro lag
  cases d with
  | zero => simp [correlation, naturalCorrelation, sumSites]
  | succ d =>
    simp only [correlation, naturalCorrelation_inflate _ _ _ (Nat.succ_pos d)]
    split
    · rw [← correlation_ofNat hu, ← correlation_ofNat hv]
      exact h _
    · rfl

end RollSpectrum
