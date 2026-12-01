import LeanProofs.Research.CyclicGauge.Grid
import LeanProofs.Research.CyclicGauge.Ring

namespace LeanProofs.CyclicGauge

open Lean.Grind Std

variable {m : Nat}

theorem cell_step (i : Fin (m+2)) :
    ((cell i).dst.val : Int) - (cell i).src.val + (m+2 : Int) * (cell i).turn = 1 := by
  simp only [cell, next]
  split <;> simp_all [seam] <;> have := i.isLt <;> omega

def complement (i : Fin (m+2)) : Gauge (m+2) where
  src := (cell i).dst
  dst := (cell i).src
  turn := 1 - (cell i).turn
  cap := 1
  step_lo := by
    dsimp [cell, next]
    split <;> simp_all [seam] <;> have := i.isLt <;> omega
  step_hi := by
    dsimp [cell, next]
    split <;> simp_all [seam] <;> have := i.isLt <;> omega

theorem complement_read (i : Fin (m+2)) (x : Frame (m+2)) :
    (complement i).read x = x.total - (cell i).read x := by
  simp only [Gauge.read, complement, Rat.intCast_sub, Rat.intCast_one]
  grind

def complementGauges (m : Nat) : List (Gauge (m+2)) :=
  (List.finRange (m+2)).flatMap fun i => [complement i, (complement i).reverse (-1)]

private theorem complement_eq (x : Frame (m+2)) (hx : exposed (complementGauges m) x)
    (i : Fin (m+2)) : (complement i).read x = 1 := by
  have incl (g : Gauge (m+2)) (hg : g ∈ [complement i, (complement i).reverse (-1)]) :
      g ∈ box m ++ complementGauges m := by
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, hg⟩
  have h1 := hx.2 (complement i) (incl (complement i) (by simp))
  have h2 := hx.2 ((complement i).reverse (-1)) (incl ((complement i).reverse (-1)) (by simp))
  change (complement i).read x ≤ (1 : Rat) at h1
  change ((complement i).reverse (-1)).read x ≤ (-1 : Rat) at h2
  rw [Gauge.read_reverse] at h2
  grind

def unit (m : Nat) : Rat := (((m+1 : Nat) : Rat))⁻¹

private theorem unit_mul (m : Nat) : (((m+1 : Nat) : Rat)) * unit m = 1 := by
  apply Rat.mul_inv_cancel
  have : (0 : Rat) < ((m+1 : Nat) : Rat) := by
    have hn : (0 : Rat) ≤ (m : Rat) := by exact Rat.intCast_nonneg.mpr (by omega : (0 : Int) ≤ m)
    simp only [Rat.natCast_add, Rat.natCast_ofNat]
    grind
  grind

def sharpFrame (m : Nat) : Frame (m+2) :=
  ⟨fun i => (i.val : Rat) * unit m, ((m+2 : Nat) : Rat) * unit m⟩

private theorem sharp_cell (i : Fin (m+2)) : (cell i).read (sharpFrame m) = unit m := by
  by_cases h : i.val + 1 < m+2
  · rw [read_cell_inside _ _ h]
    simp only [sharpFrame, Rat.natCast_add, Rat.natCast_ofNat]
    grind
  · rw [read_cell_seam _ _ h]
    have hi : i.val = m+1 := by have := i.isLt; omega
    simp [sharpFrame, seam]
    rw [hi]
    simp only [Rat.natCast_add, Rat.natCast_ofNat]
    grind

private theorem unit_bounds (m : Nat) : 0 ≤ unit m ∧ unit m ≤ 1 := by
  have hp : (0 : Rat) < ((m+1 : Nat) : Rat) := by
    have hn : (0 : Rat) ≤ (m : Rat) := by exact Rat.intCast_nonneg.mpr (by omega : (0 : Int) ≤ m)
    simp only [Rat.natCast_add, Rat.natCast_ofNat]
    grind
  have hi : 0 < unit m := Rat.inv_pos.mpr hp
  have hm := unit_mul m
  simp only [Rat.natCast_add, Rat.natCast_ofNat] at hm
  have hn : (0 : Rat) ≤ (m : Rat) := by exact Rat.intCast_nonneg.mpr (by omega : (0 : Int) ≤ m)
  have hprod : (0 : Rat) ≤ (m : Rat) * unit m := Rat.mul_nonneg hn (by grind)
  constructor <;> grind

theorem sharp_feasible (m : Nat) : exposed (complementGauges m) (sharpFrame m) := by
  constructor
  · simp [sharpFrame, seam]
  · intro g hg
    rcases List.mem_append.mp hg with hb | hc
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · change (cell i).read (sharpFrame m) ≤ 1
        rw [sharp_cell]; exact (unit_bounds m).2
      · rw [Gauge.read_reverse]
        change -(cell i).read (sharpFrame m) ≤ 0
        rw [sharp_cell]; have := (unit_bounds m).1; grind
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      have he : (complement i).read (sharpFrame m) = 1 := by
        rw [complement_read, sharp_cell]
        change ((m+2 : Nat) : Rat) * unit m - unit m = 1
        have hm := unit_mul m
        simp only [Rat.natCast_add, Rat.natCast_ofNat] at hm ⊢
        grind
      rcases hi with rfl | rfl
      · change (complement i).read (sharpFrame m) ≤ 1; rw [he]; exact Rat.le_refl
      · change ((complement i).reverse (-1)).read (sharpFrame m) ≤ (-1 : Rat)
        rw [Gauge.read_reverse, he]; exact Rat.le_refl

theorem exposed_uniform (x : Frame (m+2)) (hx : exposed (complementGauges m) x) :
    (∀ i, (cell i).read x = unit m) ∧ (∀ i, x.p i = (i.val : Rat) * unit m) := by
  have hs (i : Fin (m+2)) : (cell i).read x = x.total - 1 := by
    have h := complement_eq x hx i
    rw [complement_read] at h
    grind
  obtain ⟨hp, ht⟩ := uniform_coordinates x hx.1 (x.total - 1) hs
  have hm := unit_mul m
  have hc : x.total - 1 = unit m := by
    simp only [Rat.natCast_add, Rat.natCast_ofNat] at ht hm
    grind
  exact ⟨fun i => by rw [hs, hc], fun i => by rw [hp, hc]⟩

theorem sharp_no_small_grid (x : Frame (m+2)) (hx : exposed (complementGauges m) x)
    (d : Nat) (hd : 0 < d) (hlt : d < m+1) : ¬ OnGrid d x := by
  intro hg
  let one : Fin (m+2) := ⟨1, by omega⟩
  obtain ⟨k, hk⟩ := hg.2 one
  have hp := (exposed_uniform x hx).2 one
  simp [one] at hp hk
  rw [hp] at hk
  have hden : (0 : Rat) < ((m+1 : Nat) : Rat) := by
    have hn : (0 : Rat) ≤ (m : Rat) := by exact Rat.intCast_nonneg.mpr (by omega : (0 : Int) ≤ m)
    simp only [Rat.natCast_add, Rat.natCast_ofNat]
    grind
  have hdpos : (0 : Rat) < (d : Rat) := by
    exact Rat.intCast_pos.mpr (by omega : (0 : Int) < d)
  have hpos : (0 : Rat) < (d : Rat) * unit m :=
    Rat.mul_pos hdpos (Rat.inv_pos.mpr hden)
  have hlt' : (d : Rat) < ((m+1 : Nat) : Rat) := by
    exact Rat.intCast_lt_intCast.mpr (by omega : (d : Int) < (m+1 : Nat))
  have hsmall : (d : Rat) * unit m < 1 := by
    change (d : Rat) / ((m+1 : Nat) : Rat) < 1
    apply (Rat.div_lt_iff hden).2
    simpa using hlt'
  rw [hk] at hpos hsmall
  have hkpos : (0 : Int) < k := Rat.intCast_pos.mp hpos
  have hklt : k < 1 := Rat.intCast_lt_intCast.mp (by simpa using hsmall)
  omega

theorem complement_sharp (m : Nat) :
    (∃ x : Frame (m+2), exposed (complementGauges m) x) ∧
    ∀ x : Frame (m+2), exposed (complementGauges m) x →
      ∀ d : Nat, 0 < d → d < m+1 → ¬ OnGrid d x := by
  exact ⟨⟨sharpFrame m, sharp_feasible m⟩, fun x hx d hd hlt =>
    sharp_no_small_grid x hx d hd hlt⟩

end LeanProofs.CyclicGauge
