import LeanProofs.Research.CyclicGauge.Model

namespace LeanProofs.CyclicGauge

open Lean.Grind Std

variable {n : Nat}

def Gauge.reverse (g : Gauge n) (cap : Int) : Gauge n where
  src := g.dst
  dst := g.src
  turn := -g.turn
  cap := cap
  step_lo := by have := g.step_hi; rw [Int.mul_neg]; omega
  step_hi := by have := g.step_lo; rw [Int.mul_neg]; omega

theorem Gauge.read_reverse (g : Gauge n) (cap : Int) (x : Frame n) :
    (g.reverse cap).read x = -g.read x := by
  simp only [Gauge.read, Gauge.reverse, Rat.intCast_neg]
  grind

variable {m : Nat}

def seam : Fin (m+2) := ⟨0, by omega⟩

def next (i : Fin (m+2)) : Fin (m+2) :=
  if h : i.val+1 < m+2 then ⟨i.val+1, h⟩ else seam

def cell (i : Fin (m+2)) : Gauge (m+2) where
  src := i
  dst := next i
  turn := if i.val+1 < m+2 then 0 else 1
  cap := 1
  step_lo := by
    dsimp only [next]
    split <;> simp_all [seam] <;> have := i.isLt <;> omega
  step_hi := by
    dsimp only [next]
    split <;> simp_all [seam] <;> have := i.isLt <;> omega

theorem read_cell_inside (x : Frame (m+2)) (i : Fin (m+2)) (h : i.val+1 < m+2) :
    (cell i).read x = x.p ⟨i.val+1, h⟩ - x.p i := by
  simp [cell, Gauge.read, next, h, Rat.zero_mul, Rat.add_zero]

theorem read_cell_seam (x : Frame (m+2)) (i : Fin (m+2)) (h : ¬i.val+1 < m+2) :
    (cell i).read x = x.p seam - x.p i + x.total := by
  simp [cell, Gauge.read, next, h, Rat.one_mul]

def box (m : Nat) : List (Gauge (m+2)) :=
  (List.finRange (m+2)).flatMap fun i => [cell i, (cell i).reverse 0]

def exposed (gauges : List (Gauge (m+2))) (x : Frame (m+2)) : Prop :=
  Feasible seam (box m ++ gauges) x

theorem box_read {gauges : List (Gauge (m+2))} {x : Frame (m+2)} (h : exposed gauges x)
    (i : Fin (m+2)) : 0 ≤ (cell i).read x ∧ (cell i).read x ≤ 1 := by
  have incl (g : Gauge (m+2)) (hg : g ∈ [cell i, (cell i).reverse 0]) :
      g ∈ box m ++ gauges := by
    apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, hg⟩
  have hl := h.2 _ (incl (cell i) (by simp))
  have hr := h.2 _ (incl ((cell i).reverse 0) (by simp))
  change (cell i).read x ≤ (1 : Int) at hl
  rw [Gauge.read_reverse] at hr
  change -(cell i).read x ≤ (0 : Int) at hr
  constructor <;> grind

private theorem uniform_prefix (x : Frame (m+2)) (ha : x.p seam = 0) (c : Rat)
    (hs : ∀ i, (cell i).read x = c) (j : Nat) (hj : j < m+2) :
    x.p ⟨j, hj⟩ = (j : Rat) * c := by
  induction j with
  | zero =>
    change x.p seam = (0 : Rat) * c
    rw [ha, Rat.zero_mul]
  | succ j ih =>
    have hj' : j < m+2 := by omega
    have he := hs ⟨j, hj'⟩
    rw [read_cell_inside x ⟨j, hj'⟩ hj, ih hj'] at he
    simp only [Rat.natCast_add, Rat.natCast_ofNat]
    grind

theorem uniform_coordinates (x : Frame (m+2)) (ha : x.p seam = 0) (c : Rat)
    (hs : ∀ i, (cell i).read x = c) :
    (∀ i, x.p i = (i.val : Rat)*c) ∧ x.total = ((m+2 : Nat) : Rat)*c := by
  have hp (i : Fin (m+2)) : x.p i = (i.val : Rat)*c := uniform_prefix x ha c hs i.val i.isLt
  refine ⟨hp, ?_⟩
  let last : Fin (m+2) := ⟨m+1, by omega⟩
  have hl := hs last
  rw [read_cell_seam x last (by dsimp [last]; omega), ha, hp last] at hl
  change (0 : Rat) - ((m+1 : Nat) : Rat)*c + x.total = c at hl
  simp only [Rat.natCast_add, Rat.natCast_ofNat] at hl ⊢
  grind

/-- The physical losses uniquely determine an anchored frame. -/
theorem frame_eq_of_cell_reads {x y : Frame (m+2)} (hx : x.p seam = 0) (hy : y.p seam = 0)
    (h : ∀ i, (cell i).read x = (cell i).read y) : x = y := by
  let d := x.move y.neg 1
  have hd : d.p seam = 0 := by
    simp [d, Frame.move, Frame.neg, hx, hy]
    grind
  have hzero (i : Fin (m+2)) : (cell i).read d = 0 := by
    simp only [d, Gauge.read_move, Gauge.read_neg]
    rw [h i]
    grind
  obtain ⟨hp, ht⟩ := uniform_coordinates d hd 0 hzero
  cases x with
  | mk xp xt =>
    cases y with
    | mk yp yt =>
      simp only [Frame.mk.injEq]
      constructor
      · funext i
        have hi := hp i
        dsimp only [d, Frame.move, Frame.neg] at hi
        grind
      · dsimp only [d, Frame.move, Frame.neg] at ht
        grind

theorem box_traps (gauges : List (Gauge (m+2))) : Trapped seam (box m ++ gauges) := by
  intro d ha hr
  have hi (i : Fin (m+2)) : (cell i).read d = 0 := by
    have h (g : Gauge (m+2)) (hg : g ∈ [cell i, (cell i).reverse 0]) : g.read d ≤ 0 := by
      apply hr _ (List.mem_append_left _ ?_)
      exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, hg⟩
    have hu := h (cell i) (by simp)
    have hl := h ((cell i).reverse 0) (by simp)
    rw [Gauge.read_reverse] at hl
    grind
  obtain ⟨hp, ht⟩ := uniform_coordinates d ha 0 hi
  cases d with
  | mk p total =>
    simp only [Frame.zero, Frame.mk.injEq]
    exact ⟨funext (fun i => by simpa [Rat.mul_zero] using hp i), by simpa [Rat.mul_zero] using ht⟩

end LeanProofs.CyclicGauge
