import Std

namespace LeanProofs.LaminatedGauge

/-- The rational `x` belongs to the grid with denominator `d`. -/
def On (d : Nat) (x : Rat) : Prop :=
  ∃ k : Int, (d : Rat) * x = (k : Rat)

namespace On

theorem intCast (d : Nat) (k : Int) : On d (k : Rat) := by
  exact ⟨(d : Int) * k, by rw [Rat.intCast_mul, Rat.intCast_natCast]⟩

theorem zero (d : Nat) : On d 0 := by
  simpa using intCast d 0

theorem add {d : Nat} {x y : Rat} (hx : On d x) (hy : On d y) : On d (x + y) := by
  obtain ⟨kx, hkx⟩ := hx
  obtain ⟨ky, hky⟩ := hy
  refine ⟨kx + ky, ?_⟩
  rw [Rat.intCast_add, ← hkx, ← hky, Rat.mul_add]

theorem sub {d : Nat} {x y : Rat} (hx : On d x) (hy : On d y) : On d (x - y) := by
  obtain ⟨kx, hkx⟩ := hx
  obtain ⟨ky, hky⟩ := hy
  refine ⟨kx - ky, ?_⟩
  rw [Rat.intCast_sub, ← hkx, ← hky]
  grind

theorem mul_intCast {d : Nat} {x : Rat} (hx : On d x) (k : Int) : On d ((k : Rat) * x) := by
  obtain ⟨j, hj⟩ := hx
  refine ⟨k * j, ?_⟩
  rw [Rat.intCast_mul, ← hj]
  grind

/-- A grid point remains on the grid for any multiple of its denominator. -/
theorem of_dvd {d e : Nat} {x : Rat} (hx : On d x) (hde : d ∣ e) : On e x := by
  obtain ⟨m, rfl⟩ := hde
  obtain ⟨k, hk⟩ := hx
  refine ⟨(m : Int) * k, ?_⟩
  rw [Rat.intCast_mul, Rat.intCast_natCast, Rat.natCast_mul, ← hk]
  grind

/-- A row with an integer right-hand side introduces at most one slope factor. -/
theorem of_row {a d : Nat} {k : Int} {z next : Rat}
    (hrow : (a : Rat) * z + next = (k : Rat)) (hnext : On d next) : On (a * d) z := by
  have hz : (a : Rat) * z = (k : Rat) - next := by
    rw [← hrow, Rat.add_sub_cancel]
  obtain ⟨j, hj⟩ := (intCast d k).sub hnext
  refine ⟨j, ?_⟩
  rw [Rat.natCast_mul, Rat.mul_comm (a : Rat), Rat.mul_assoc, hz, hj]

end On

structure Link where
  anchor : Option Int
  row : Option (Nat × Int)

/-- An optional integer equality for a reference. -/
def AnchorHolds (anchor : Option Int) (z : Rat) : Prop :=
  ∀ k : Int, anchor = some k → z = (k : Rat)

@[simp] theorem anchorHolds_none (z : Rat) : AnchorHolds none z := by
  simp [AnchorHolds]

@[simp] theorem anchorHolds_some (k : Int) (z : Rat) :
    AnchorHolds (some k) z ↔ z = (k : Rat) := by
  simp [AnchorHolds]

/-- The local anchor and the row relating one reference to its successor. -/
def Link.Holds (l : Link) (z next : Rat) : Prop :=
  AnchorHolds l.anchor z ∧
    ∀ (a : Nat) (k : Int), l.row = some (a, k) → (a : Rat) * z + next = (k : Rat)

/-- One reference per link, with successor `0` at the end of the path. -/
inductive Solution : List Link → List Rat → Prop where
  | nil : Solution [] []
  | cons {l : Link} {ls : List Link} {z : Rat} {zs : List Rat} :
      l.Holds z (zs.headD 0) → Solution ls zs → Solution (l :: ls) (z :: zs)

@[simp] theorem Solution.cons_iff {l : Link} {ls : List Link} {z : Rat} {zs : List Rat} :
    Solution (l :: ls) (z :: zs) ↔ l.Holds z (zs.headD 0) ∧ Solution ls zs := by
  constructor
  · intro h
    cases h with
    | cons hl hs => exact ⟨hl, hs⟩
  · exact fun ⟨hl, hs⟩ => .cons hl hs

theorem Solution.length_eq {links : List Link} {refs : List Rat} (h : Solution links refs) :
    refs.length = links.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- A path solution with an optional constraint on the head, including the terminal zero. -/
def AnchoredSolution (anchor : Option Int) (links : List Link) (refs : List Rat) : Prop :=
  Solution links refs ∧ AnchorHolds anchor (refs.headD 0)

/-- The slope of the row, with zero for an absent row. -/
def Link.slope (l : Link) : Nat := (l.row.map Prod.fst).getD 0

/-- The common denominator supplied by the rows of the path. -/
def denominator (links : List Link) : Nat := (links.map fun l => max 1 l.slope).prod

@[simp] theorem denominator_nil : denominator [] = 1 := rfl

@[simp] theorem denominator_cons (l : Link) (ls : List Link) :
    denominator (l :: ls) = max 1 l.slope * denominator ls := by
  simp [denominator]

theorem denominator_pos (links : List Link) : 0 < denominator links := by
  induction links with
  | nil => decide
  | cons l ls ih =>
      rw [denominator_cons]
      exact Nat.mul_pos (Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left ..)) ih

/-- A positive uniform slope bound gives an exponential bound in the path length. -/
theorem denominator_le_pow (links : List Link) {cap : Nat} (hcap : 0 < cap)
    (hslope : ∀ l ∈ links, l.slope ≤ cap) : denominator links ≤ cap ^ links.length := by
  induction links with
  | nil => simp
  | cons l ls ih =>
      rw [denominator_cons, List.length_cons, Nat.pow_succ']
      apply Nat.mul_le_mul
      · exact Nat.max_le.mpr ⟨hcap, hslope l (by simp)⟩
      · exact ih fun t ht => hslope t (List.mem_cons_of_mem _ ht)

private theorem row_iff_next_anchor (l : Link) (z next : Rat) (k : Int) (hz : z = (k : Rat)) :
    (∀ (a : Nat) (b : Int), l.row = some (a, b) → (a : Rat) * z + next = (b : Rat)) ↔
      AnchorHolds (l.row.map fun (a, b) => b - (a : Int) * k) next := by
  cases hrow : l.row with
  | none => simp
  | some row =>
      obtain ⟨a, b⟩ := row
      simp only [Option.some.injEq, Prod.mk.injEq, Option.map_some, anchorHolds_some,
        Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_natCast, hz]
      constructor
      · intro h
        have heq := h a b ⟨rfl, rfl⟩
        rw [← heq, Rat.add_comm, Rat.add_sub_cancel]
      · rintro h _ _ ⟨rfl, rfl⟩
        rw [h, Rat.add_comm, Rat.sub_add_cancel]

/-- Every reference of a unique solution is on the path's grid, even with a head anchor. -/
theorem anchored_path_denominator {links : List Link} {refs : List Rat} {anchor : Option Int}
    (hsol : AnchoredSolution anchor links refs)
    (hunique : ∀ ys, AnchoredSolution anchor links ys → ys = refs) :
    ∀ z ∈ refs, On (denominator links) z := by
  induction links generalizing refs anchor with
  | nil =>
      cases hsol.1
      simp
  | cons l ls ih =>
      cases refs with
      | nil => cases hsol.1
      | cons z zs =>
          obtain ⟨⟨hlocal, hrow⟩, htail⟩ := Solution.cons_iff.mp hsol.1
          have hexternal : AnchorHolds anchor z := hsol.2
          -- Every admissible suffix here must extend to a solution of the current path.
          have tailGrid (nextAnchor : Option Int) (hnext : AnchorHolds nextAnchor (zs.headD 0))
              (extend : ∀ ys, AnchoredSolution nextAnchor ls ys →
                ∃ y, AnchoredSolution anchor (l :: ls) (y :: ys)) :
              ∀ y ∈ zs, On (denominator ls) y := by
            apply ih ⟨htail, hnext⟩
            intro ys hys
            obtain ⟨y, hy⟩ := extend ys hys
            exact congrArg List.tail (hunique (y :: ys) hy)
          suffices hgrid : On (denominator (l :: ls)) z ∧ ∀ y ∈ zs, On (denominator ls) y by
            intro y hy
            rcases List.mem_cons.mp hy with rfl | hy
            · exact hgrid.1
            · rw [denominator_cons]
              exact (hgrid.2 y hy).of_dvd (Nat.dvd_mul_left ..)
          by_cases hanchors : anchor = none ∧ l.anchor = none
          · have hlocal' (y : Rat) : AnchorHolds l.anchor y := by simp [hanchors.2]
            have hexternal' (y : Rat) : AnchorHolds anchor y := by simp [hanchors.1]
            -- A missing row or a zero slope leaves the head freely variable.
            have headFree (hfree : ∀ y, l.Holds y (zs.headD 0)) : False := by
              have pinned (y : Rat) : y = z :=
                congrArg (fun xs => xs.headD 0)
                  (hunique (y :: zs) ⟨.cons (hfree y) htail, hexternal' y⟩)
              have h : (0 : Rat) ≠ 1 := by decide
              exact h ((pinned 0).trans (pinned 1).symm)
            cases hrowOption : l.row with
            | none => exact (headFree fun y => ⟨hlocal' y, by simp [hrowOption]⟩).elim
            | some row =>
                obtain ⟨a, k⟩ := row
                have ha : a ≠ 0 := by
                  intro ha
                  subst a
                  have hnext : zs.headD 0 = (k : Rat) := by
                    simpa [Rat.zero_add] using hrow 0 k hrowOption
                  apply headFree
                  refine fun y => ⟨hlocal' y, ?_⟩
                  simp only [hrowOption, Option.some.injEq, Prod.mk.injEq]
                  rintro _ _ ⟨rfl, rfl⟩
                  change (0 : Rat) * y + zs.headD 0 = (k : Rat)
                  simpa only [Rat.zero_mul, Rat.zero_add] using hnext
                -- A nonzero slope reconstructs the head for any solution of the suffix.
                have haRat : (a : Rat) ≠ 0 := fun h => ha (Rat.natCast_eq_zero_iff.mp h)
                have hgrid : ∀ y ∈ zs, On (denominator ls) y := by
                  apply tailGrid none (anchorHolds_none _)
                  intro ys hys
                  refine ⟨((k : Rat) - ys.headD 0) / (a : Rat), .cons ⟨hlocal' _, ?_⟩ hys.1,
                    hexternal' _⟩
                  simp only [hrowOption, Option.some.injEq, Prod.mk.injEq]
                  rintro _ _ ⟨rfl, rfl⟩
                  rw [Rat.mul_comm (a : Rat), Rat.div_mul_cancel haRat, Rat.sub_add_cancel]
                have hnext : On (denominator ls) (zs.headD 0) := by
                  cases zs with
                  | nil => exact On.zero _
                  | cons y ys => exact hgrid y (by simp)
                refine ⟨?_, hgrid⟩
                simpa [Link.slope, hrowOption, Nat.max_eq_right (Nat.pos_of_ne_zero ha)] using
                  On.of_row (hrow a k hrowOption) hnext
          · obtain ⟨k, hk⟩ : ∃ k : Int, z = (k : Rat) := by
              cases he : anchor with
              | some k => exact ⟨k, hexternal k he⟩
              | none =>
                  cases hl : l.anchor with
                  | some k => exact ⟨k, hlocal k hl⟩
                  | none => exact (hanchors ⟨he, hl⟩).elim
            -- Substitution of the fixed head leaves an integer anchor on the next reference.
            refine ⟨hk ▸ On.intCast _ k, ?_⟩
            apply tailGrid (l.row.map fun (a, b) => b - (a : Int) * k)
              ((row_iff_next_anchor l z (zs.headD 0) k hk).mp hrow)
            intro ys hys
            exact ⟨z, .cons ⟨hlocal, (row_iff_next_anchor l z (ys.headD 0) k hk).mpr hys.2⟩ hys.1,
              hexternal⟩

/-- A uniquely determined path has a positive common denominator given by its slope product. -/
theorem path_denominator {links : List Link} {refs : List Rat}
    (hsol : Solution links refs) (hunique : ∀ ys, Solution links ys → ys = refs) :
    0 < denominator links ∧ ∀ z ∈ refs, On (denominator links) z :=
  ⟨denominator_pos links,
    anchored_path_denominator ⟨hsol, anchorHolds_none _⟩ fun ys hys => hunique ys hys.1⟩

end LeanProofs.LaminatedGauge
