import LeanProofs.Research.RollSpectrum.Homometry

/-! Exact inverse fiber of a cyclic binary two-point measurement. -/
namespace RollThree.Fiber

open RollSpectrum

/-- The character at the left end of each displayed period is site zero. -/
def quiet : BinaryWord := wordOfList ("000101001000111010110111".toList.map (· == '1'))
def growing : BinaryWord := wordOfList ("010100110000101011001111".toList.map (· == '1'))

def target : List Nat := [12, 5, 6, 5, 6, 7, 6, 5, 6, 7, 6, 7, 0]

def lagTable (w : BinaryWord) : List Nat := (List.range 13).map (naturalCorrelation 24 w)

def Antipodal (w : BinaryWord) : Prop := ∀ i, w (i + 12) = !w i

private def site (a : Fin 24) (rev : Bool) (i : Nat) : Nat :=
  (a.val + (if rev then 24 - i % 24 else i % 24)) % 24

/-- A change of origin and, when requested, a reversal of time. -/
def reindex (a : Fin 24) (rev : Bool) (w : BinaryWord) : BinaryWord := fun i =>
  w (site a rev i)

def InOrbit (w representative : BinaryWord) : Prop :=
  ∃ (a : Fin 24) (rev : Bool), w = reindex a rev representative

private def fourAt (w : BinaryWord) (i : Nat) : Nat :=
  indicator (w i && w (i+1) && w (i+2) && w (i+3))

def fourCount (w : BinaryWord) : Nat := sumSites 24 (fourAt w)

private theorem summand_le {n : Nat} (f : Nat → Nat) {i : Nat} (hi : i < n) :
    f i ≤ sumSites n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumSites]
    by_cases h : i < n
    · have := ih h
      omega
    · have : i = n := by omega
      subst i
      omega

private theorem sum_add (n : Nat) (f g : Nat → Nat) :
    sumSites n (fun i => f i + g i) = sumSites n f + sumSites n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumSites, ih]; omega

private theorem sum_ones (n : Nat) : sumSites n (fun _ => 1) = n := by
  induction n <;> simp_all [sumSites]

/-- At half weight, exclusion of opposite ones forces every diameter to be occupied. -/
theorem antipodal_of_counts {w : BinaryWord} (hw : CellPeriodic 24 w)
    (weight : oneCount 24 w = 12) (opposite : naturalCorrelation 24 w 12 = 0) :
    Antipodal w := by
  let f := fun i => indicator (w i)
  let paired := fun i => f i + f (i+12)
  have atMost (i : Nat) (hi : i < 12) : paired i ≤ 1 := by
    have h := summand_le (fun j => indicator (w j && w (j+12))) (i := i) (by omega : i < 24)
    change _ ≤ naturalCorrelation 24 w 12 at h
    rw [opposite] at h
    dsimp [paired, f]
    cases h₁ : w i <;> cases h₂ : w (i+12) <;> simp_all [indicator]
  have occupied : sumSites 12 paired = 12 := by
    change sumSites (2 * 12) f = 12 at weight
    rw [sumSites_cells] at weight
    unfold paired
    rw [sum_add]
    simpa only [sumSites, Nat.zero_mul, Nat.one_mul, Nat.zero_add,
      Nat.add_comm 12] using weight
  let missing := fun i => 1 - paired i
  have balance : sumSites 12 missing + sumSites 12 paired = 12 := by
    rw [← sum_add, ← sum_ones 12]
    apply sumSites_congr
    intro i hi
    have := atMost i hi
    dsimp [missing]
    omega
  have half (i : Nat) (hi : i < 12) : w (i+12) = !w i := by
    have h := summand_le missing hi
    have u := atMost i hi
    have z : missing i = 0 := by omega
    change 1 - paired i = 0 at z
    have e : paired i = 1 := by omega
    dsimp [paired, f] at e
    cases h₁ : w i <;> cases h₂ : w (i+12) <;> simp_all [indicator]
  intro i
  rw [← hw.at_mod i, ← hw.at_mod (i+12), ← Nat.mod_add_mod]
  let j := i % 24
  change w ((j+12)%24) = !w j
  have hj : j < 24 := Nat.mod_lt _ (by decide)
  by_cases h : j < 12
  · rw [Nat.mod_eq_of_lt (by omega), half j h]
  · have hj' : j = (j-12) + 12 := by omega
    have hwrap : (j+12)%24 = j-12 := by omega
    rw [hwrap, hj', half (j-12) (by omega), Bool.not_not]
    simp

private def pack : Nat → BinaryWord → Nat
  | 0, _ => 0
  | n+1, w => 2 * pack n (fun i => w (i+1)) + (w 0).toNat

private def decode (k : Nat) : BinaryWord := fun i =>
  if i % 24 < 12 then k.testBit (i % 24) else !k.testBit (i % 24 - 12)

private theorem pack_lt (n : Nat) (w : BinaryWord) : pack n w < 2^n := by
  induction n generalizing w with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [pack, Nat.pow_succ]
    have := ih (fun i => w (i+1))
    cases w 0 <;> simp [Bool.toNat] <;> omega

private theorem pack_bit (n : Nat) (w : BinaryWord) (i : Nat) (hi : i < n) :
    (pack n w).testBit i = w i := by
  induction n generalizing w i with
  | zero => omega
  | succ n ih =>
    rw [pack]
    cases i with
    | zero => rw [Nat.testBit_zero]; cases w 0 <;> simp [Bool.toNat, Nat.add_mod]
    | succ i =>
      rw [Nat.testBit_succ]
      have div : (2 * pack n (fun j => w (j+1)) + (w 0).toNat) / 2 =
          pack n (fun j => w (j+1)) := by cases w 0 <;> simp [Bool.toNat] <;> omega
      rw [div]
      exact ih _ i (by omega)

private theorem decode_pack {w : BinaryWord} (hw : CellPeriodic 24 w) (ha : Antipodal w) :
    decode (pack 12 w) = w := by
  funext i
  rw [← hw.at_mod i]
  unfold decode
  have h := Nat.mod_lt i (by decide : 0 < 24)
  split
  · exact pack_bit _ _ _ (by assumption)
  · rw [pack_bit _ _ _ (by omega), ← ha]
    congr 1
    omega

private def orbitCodes (w : BinaryWord) : List Nat :=
  [false, true].flatMap fun rev => (List.finRange 24).map fun a => pack 12 (reindex a rev w)

/-- Short circuit on the first mismatching lag. -/
private def fiveTests (w : BinaryWord) : Bool :=
  naturalCorrelation 24 w 1 == 5 && naturalCorrelation 24 w 2 == 6 &&
  naturalCorrelation 24 w 3 == 5 && naturalCorrelation 24 w 4 == 6 &&
  naturalCorrelation 24 w 5 == 7

/-- Checking in blocks bounds the size of individual kernel reductions. -/
private def checkBlock (hi : Nat) : Bool :=
  (List.range 256).all fun lo =>
    let k := 256 * hi + lo
    !fiveTests (decode k) || (orbitCodes quiet ++ orbitCodes growing).contains k

set_option maxRecDepth 4096 in
private theorem certificate : ∀ hi : Fin 16, checkBlock hi.val = true := by
  repeat' (apply Fin.forall_fin_succ.mpr; constructor)
  all_goals decide +kernel

private def windowStart (a : Fin 24) (rev : Bool) (i : Nat) : Nat :=
  site a rev (if rev then i+3 else i)

private theorem start_perm : ∀ (a : Fin 24) (rev : Bool),
    ((List.range 24).map (windowStart a rev)).Perm (List.range 24) := by decide +kernel

private theorem window_offsets : ∀ (a i : Fin 24) (rev : Bool) (d : Fin 4),
    site a rev (i.val + d.val) =
      (windowStart a rev i.val + (if rev then 3-d.val else d.val)) % 24 := by decide +kernel

private theorem sum_as_list (n : Nat) (f : Nat → Nat) :
    sumSites n f = ((List.range n).map f).sum := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumSites, List.range_succ, ih]

/-- Reversing a four-site window sends its last site to the new start. -/
theorem fourCount_reindex {w : BinaryWord} (hw : CellPeriodic 24 w) (a : Fin 24) (rev : Bool) :
    fourCount (reindex a rev w) = fourCount w := by
  unfold fourCount
  calc
    _ = sumSites 24 (fun i => fourAt w (windowStart a rev i)) := by
      apply sumSites_congr
      intro i hi
      have sample (d : Fin 4) :
          reindex a rev w (i + d.val) =
            w (windowStart a rev i + (if rev then 3-d.val else d.val)) :=
        (congrArg w (window_offsets a ⟨i, hi⟩ rev d)).trans (hw.at_mod _)
      have h0 := sample 0
      have h1 := sample 1
      have h2 := sample 2
      have h3 := sample 3
      change reindex a rev w (i+3) =
        w (windowStart a rev i + (if rev then 3-3 else 3)) at h3
      cases rev <;> simp at h0 h1 h2 h3 <;>
        simp only [fourAt, h0, h1, h2, h3, Bool.and_comm, Bool.and_assoc]
    _ = _ := by
      rw [sum_as_list, sum_as_list]
      simpa only [List.map_map, Function.comp_def] using ((start_perm a rev).map (fourAt w)).sum_nat

theorem quiet_fourCount : fourCount quiet = 0 := by decide +kernel
theorem growing_fourCount : fourCount growing = 1 := by decide +kernel

theorem quiet_periodic : CellPeriodic 24 quiet := wordOfList_periodic _
theorem growing_periodic : CellPeriodic 24 growing := wordOfList_periodic _

theorem orbits_disjoint {w : BinaryWord} (hq : InOrbit w quiet) (hg : InOrbit w growing) :
    False := by
  obtain ⟨a, r, h⟩ := hq
  obtain ⟨b, s, h'⟩ := hg
  have eq := congrArg fourCount (h.symm.trans h')
  rw [fourCount_reindex quiet_periodic, fourCount_reindex growing_periodic,
    quiet_fourCount, growing_fourCount] at eq
  contradiction

private theorem table_entry {w : BinaryWord} (h : lagTable w = target) (k : Nat) (hk : k < 13) :
    some (naturalCorrelation 24 w k) = target[k]? := by
  simpa only [lagTable, List.getElem?_map, List.getElem?_range hk, Option.map_some] using
    congrArg (fun xs : List Nat => xs[k]?) h

theorem antipodal_of_table {w : BinaryWord} (hw : CellPeriodic 24 w) (h : lagTable w = target) :
    Antipodal w := by
  have wt : naturalCorrelation 24 w 0 = 12 := Option.some.inj (table_entry h 0 (by decide))
  apply antipodal_of_counts hw
  · simpa [naturalCorrelation, oneCount] using wt
  · exact Option.some.inj (table_entry h 12 (by decide))

private theorem tests_of_table {w : BinaryWord} (h : lagTable w = target) : fiveTests w = true := by
  simp only [fiveTests, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨⟨⟨Option.some.inj (table_entry h 1 (by decide)),
    Option.some.inj (table_entry h 2 (by decide))⟩, Option.some.inj (table_entry h 3 (by decide))⟩,
    Option.some.inj (table_entry h 4 (by decide))⟩, Option.some.inj (table_entry h 5 (by decide))⟩

private theorem reindex_periodic (w : BinaryWord) (a : Fin 24) (r : Bool) :
    CellPeriodic 24 (reindex a r w) := by intro i; simp [reindex, site]

set_option maxHeartbeats 0 in
private theorem image_tables : ∀ (a : Fin 24) (r : Bool),
    lagTable (reindex a r quiet) = target ∧ lagTable (reindex a r growing) = target := by decide +kernel

private theorem orbit_of_code {w v : BinaryWord} (hw : CellPeriodic 24 w) (ha : Antipodal w)
    (tables : ∀ a r, lagTable (reindex a r v) = target)
    (mem : pack 12 w ∈ orbitCodes v) : InOrbit w v := by
  obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp mem
  obtain ⟨a, _, eq⟩ := List.mem_map.mp hr
  refine ⟨a, r, ?_⟩
  have hp := reindex_periodic v a r
  exact (decode_pack hw ha).symm.trans ((congrArg decode eq.symm).trans
    (decode_pack hp (antipodal_of_table hp (tables a r))))

private theorem classify_tests {w : BinaryWord} (hw : CellPeriodic 24 w) (ha : Antipodal w)
    (h : fiveTests w = true) : InOrbit w quiet ∨ InOrbit w growing := by
  have pass : fiveTests (decode (pack 12 w)) = true := by rwa [decode_pack hw ha]
  let k := pack 12 w
  have bound : k < 4096 := pack_lt 12 w
  have block := certificate ⟨k / 256, by omega⟩
  have mem := List.all_eq_true.mp block (k % 256) (List.mem_range.mpr (by omega))
  change (!fiveTests (decode (256 * (k/256) + k%256)) ||
    (orbitCodes quiet ++ orbitCodes growing).contains (256 * (k/256) + k%256)) = true at mem
  rw [show 256 * (k/256) + k%256 = k by omega] at mem
  simp only [k, pass, Bool.not_true, Bool.false_or, List.contains_iff_mem, List.mem_append] at mem
  rcases mem with q | g
  · exact Or.inl (orbit_of_code hw ha (fun a r => (image_tables a r).1) q)
  · exact Or.inr (orbit_of_code hw ha (fun a r => (image_tables a r).2) g)

/-- After diametric complementation, the five interior measurements suffice. -/
theorem classify_antipodal {w : BinaryWord} (hw : CellPeriodic 24 w) (ha : Antipodal w)
    (h₁ : naturalCorrelation 24 w 1 = 5) (h₂ : naturalCorrelation 24 w 2 = 6)
    (h₃ : naturalCorrelation 24 w 3 = 5) (h₄ : naturalCorrelation 24 w 4 = 6)
    (h₅ : naturalCorrelation 24 w 5 = 7) : InOrbit w quiet ∨ InOrbit w growing :=
  classify_tests hw ha (by simp [fiveTests, h₁, h₂, h₃, h₄, h₅])

/-- The unrestricted inverse fiber, with both directions and exclusive orbit membership. -/
theorem exact_inverse_fiber (w : BinaryWord) (hw : CellPeriodic 24 w) :
    lagTable w = target ↔
      (InOrbit w quiet ∧ ¬ InOrbit w growing) ∨ (InOrbit w growing ∧ ¬ InOrbit w quiet) := by
  constructor
  · intro h
    rcases classify_tests hw (antipodal_of_table hw h) (tests_of_table h) with q | g
    · exact Or.inl ⟨q, orbits_disjoint q⟩
    · exact Or.inr ⟨g, fun q => orbits_disjoint q g⟩
  · rintro (⟨⟨a, r, rfl⟩, _⟩ | ⟨⟨a, r, rfl⟩, _⟩)
    · exact (image_tables a r).1
    · exact (image_tables a r).2

/-- All choices of time origin, in both reading directions. -/
def orbitRecords (v : BinaryWord) : List BinaryWord :=
  [false, true].flatMap fun r => (List.finRange 24).map fun a => reindex a r v

theorem mem_orbitRecords {w v : BinaryWord} : w ∈ orbitRecords v ↔ InOrbit w v := by
  simp only [orbitRecords, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨r, _, a, e⟩
    exact ⟨a, r, e.symm⟩
  · rintro ⟨a, r, e⟩
    exact ⟨r, by cases r <;> simp, a, e.symm⟩

private theorem distinct_of_codes (v : BinaryWord) (h : (orbitCodes v).Nodup) :
    (orbitRecords v).Nodup := by
  have hmap : ((orbitRecords v).map (pack 12)).Nodup := by
    simpa only [orbitRecords, List.map_flatMap, List.map_map, Function.comp_def, orbitCodes] using h
  exact List.Pairwise.of_map (pack 12) (fun _ _ ne e => ne (congrArg _ e)) hmap

/-- Each orbit has 48 distinct streams when origin and orientation are retained. -/
theorem orbit_sizes :
    (orbitRecords quiet).length = 48 ∧ (orbitRecords quiet).Nodup ∧
    (orbitRecords growing).length = 48 ∧ (orbitRecords growing).Nodup :=
  ⟨rfl, distinct_of_codes quiet (by decide +kernel),
   rfl, distinct_of_codes growing (by decide +kernel)⟩

end RollThree.Fiber
