import LeanProofs.Research.RobustWindowCapacity.Defect
import LeanProofs.Research.RobustWindowCapacity.Words

namespace LeanProofs.Research.RobustWindowCapacity.Cyclic

open Transfer

private def hopAtB (w : Nat) (a b : List Bool) (p q : Nat) : Bool :=
  (bit a p == 1) && (bit b p == 0) && (bit a q == 0) && (bit b q == 1) &&
    (List.range w).all (fun i => i == p || i == q || bit a i == bit b i)

private theorem hopAtB_iff {w p q : Nat} {a b : List Bool} :
    hopAtB w a b p q = true ↔ HopAt w a b p q := by
  simp only [hopAtB, HopAt, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, and_assoc, or_assoc]
  refine and_congr_right (fun _ => and_congr_right (fun _ => and_congr_right (fun _ =>
    and_congr_right (fun _ => ?_))))
  constructor
  · intro h i hi hip hiq
    exact ((h i hi).resolve_left hip).resolve_left hiq
  · intro h i hi
    by_cases hp : i = p
    · exact .inl hp
    by_cases hq : i = q
    · exact .inr (.inl hq)
    · exact .inr (.inr (h i hi hp hq))

def hop (w : Nat) (a b : List Bool) : Bool :=
  (List.range (w-1)).any (fun j => hopAtB w a b j (j+1)) || hopAtB w a b (w-1) 0

theorem hop_iff {w : Nat} {a b : List Bool} : hop w a b = true ↔
    (∃ j, j+1 < w ∧ HopAt w a b j (j+1)) ∨ HopAt w a b (w-1) 0 := by
  have hj (j : Nat) : j < w-1 ↔ j+1 < w := by omega
  simp only [hop, Bool.or_eq_true, List.any_eq_true, List.mem_range, hopAtB_iff, hj]

private theorem hops_disjoint {w j : Nat} {a c : List Bool} (hj : j+1 < w)
    (h : HopAt w a c j (j+1)) (hs : HopAt w a c (w-1) 0) : False := by
  by_cases h0 : j = 0
  · subst j
    have h1 := h.1
    have h2 := hs.2.2.1
    omega
  · have he := hs.2.2.2.2 j (by omega) (by omega) h0
    have h1 := h.1
    have h2 := h.2.1
    omega

private def unitWitness (w r : Nat) (a b c : List Bool) : Prop :=
  allowed w r a b = true ∧ cost w r a b = 0 ∧ allowed w r b c = true ∧ cost w r b c = 1

private theorem witnesses_hop {w r : Nat} {a c : List Bool} (hw : 1 < w) (ha : a.length = w)
    (hc : c.length = w) (hra : flags a = r) (hrc : flags c = r) :
    (∃ b, unitWitness w r a b c) ↔ hop w a c = true := by
  rw [hop_iff, ← interior_hop_iff ha hc hra hrc, ← seam_hop_iff hw ha hc hra hrc]
  constructor
  · rintro ⟨b, hv, h0, hv', h1⟩
    by_cases hb : flags b = r
    · have he := zero_to_saturated hv h0 hb
      subst b
      exact .inl ⟨hv', h1⟩
    · exact .inr ⟨b, hv, h0, hb, hv', h1⟩
  · rintro (⟨hv', h1⟩ | ⟨b, hv, h0, _, hv', h1⟩)
    · have h := zero_self ha hra
      exact ⟨a, h.1, h.2, hv', h1⟩
    · exact ⟨b, hv, h0, hv', h1⟩

private theorem witness_unique {w r : Nat} {a b b' c : List Bool} (hw : 1 < w)
    (ha : a.length = w) (hc : c.length = w) (hra : flags a = r) (hrc : flags c = r)
    (h : unitWitness w r a b c) (h' : unitWitness w r a b' c) : b = b' := by
  have hex {x y : List Bool} (hx : unitWitness w r a x c) (hy : unitWitness w r a y c)
      (hx' : flags x = r) (hy' : flags y ≠ r) : False := by
    have he := zero_to_saturated hx.1 hx.2.1 hx'
    have hpair : allowed w r a c = true ∧ cost w r a c = 1 := by
      rw [he]
      exact hx.2.2
    obtain ⟨j, hj, hhop⟩ := (interior_hop_iff ha hc hra hrc).mp hpair
    have hseam := (seam_hop_iff hw ha hc hra hrc).mp ⟨y, hy.1, hy.2.1, hy', hy.2.2⟩
    exact hops_disjoint hj hhop hseam
  by_cases hb : flags b = r <;> by_cases hb' : flags b' = r
  · exact (zero_to_saturated h.1 h.2.1 hb).symm.trans (zero_to_saturated h'.1 h'.2.1 hb')
  · exact (hex h h' hb hb').elim
  · exact (hex h' h hb' hb).elim
  · exact seam_unique (by omega) hra ⟨h.1, h.2.1, hb, h.2.2⟩ ⟨h'.1, h'.2.1, hb', h'.2.2⟩

private theorem sum_swap (xs : List α) (ys : List β) (f : α → β → Int) :
    sumOver xs (fun a => sumOver ys (f a)) = sumOver ys (fun b => sumOver xs (fun a => f a b)) := by
  induction xs with
  | nil => exact (sumOver_zero _).symm
  | cons a as ih =>
    change sumOver ys (f a) + sumOver as (fun a => sumOver ys (f a)) =
      sumOver ys ((f a) + (fun b => sumOver as (fun a => f a b)))
    rw [ih, sumOver_add]

private def grade (w r d : Nat) (a b : List Bool) : Bool := allowed w r a b && cost w r a b == d

private theorem grade_iff {w r d : Nat} {a b : List Bool} :
    grade w r d a b = true ↔ allowed w r a b = true ∧ cost w r a b = d := by
  simp [grade]

def hopStep (w r : Nat) (x : State (List Bool)) (a : List Bool) : Int :=
  sumOver (blocks w) (fun b => if flags b = r ∧ hop w a b = true then x b else 0)

private theorem projected_step {w r : Nat} (hw : 1 < w) {a : List Bool}
    (ha : a.length = w) (hra : flags a = r) (x y : State (List Bool))
    (supp : ∀ b, flags b ≠ r → x b = 0)
    (same : ∀ b, b.length = w → flags b = r → x b = y b) :
    (kernel w r).coefficient 0 ((kernel w r).coefficient 1 x) a = hopStep w r y a := by
  let f b c := if grade w r 0 a b = true ∧ grade w r 1 b c = true then x c else 0
  calc
    _ = sumOver (blocks w) (fun b => sumOver (blocks w) (f b)) := by
      apply sumOver_congr
      intro b _
      change (if grade w r 0 a b = true then (kernel w r).coefficient 1 x b else 0) = _
      by_cases h : grade w r 0 a b = true
      · simp [f, h]
        rfl
      · simp [f, h, sumOver_zero]
    _ = sumOver (blocks w) (fun c => sumOver (blocks w) (fun b => f b c)) := sum_swap _ _ _
    _ = _ := by
      apply sumOver_congr
      intro c hmem
      have hc := mem_blocks.mp hmem
      by_cases hrc : flags c = r
      · change _ = if flags c = r ∧ hop w a c = true then y c else 0
        simp only [f, same c hc hrc]
        by_cases hh : hop w a c = true
        · obtain ⟨b, hb⟩ := (witnesses_hop hw ha hc hra hrc).mpr hh
          have hbm : b ∈ blocks w := mem_blocks.mpr (allowed_iff.mp hb.1).2.1
          have he := sumOver_congr (blocks w) (f := fun u =>
            if grade w r 0 a u = true ∧ grade w r 1 u c = true then y c else 0)
            (g := fun u => if u = b then y c else 0) (by
            intro u _
            by_cases hu : u = b
            · subst u
              simp [grade_iff, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
            · have hn : ¬(grade w r 0 a u = true ∧ grade w r 1 u c = true) := by
                rintro ⟨h0, h1⟩
                obtain ⟨hv, hc0⟩ := grade_iff.mp h0
                obtain ⟨hv', hc1⟩ := grade_iff.mp h1
                exact hu (witness_unique hw ha hc hra hrc ⟨hv, hc0, hv', hc1⟩ hb)
              simp [hn, hu])
          simp only [hrc, hh, and_self, ite_true]
          exact he.trans ((sumOver_single (blocks_nodup w) (fun _ => y c) b).trans (by split <;> simp_all))
        · calc
            _ = sumOver (blocks w) (fun _ => 0) := by
              apply sumOver_congr
              intro b _
              split
              · rename_i hc'
                have ⟨h0, h1⟩ := hc'
                have ⟨hv, hz⟩ := grade_iff.mp h0
                have ⟨hv', hu⟩ := grade_iff.mp h1
                exact (hh ((witnesses_hop hw ha hc hra hrc).mp ⟨b, hv, hz, hv', hu⟩)).elim
              · rfl
            _ = _ := by simp [sumOver_zero, hh]
      · simp [f, supp c hrc, hrc, sumOver_zero]

private theorem zero_on_saturated {w r : Nat} {a : List Bool} (ha : a.length = w) (hra : flags a = r)
    (x : State (List Bool)) (hs : ∀ b, flags b ≠ r → x b = 0) :
    (kernel w r).coefficient 0 x a = x a := by
  calc
    _ = sumOver (blocks w) (fun b => if b = a then x b else 0) := by
      apply sumOver_congr
      intro b _
      change (if grade w r 0 a b = true then x b else 0) = _
      by_cases h : b = a
      · subst b
        have he := zero_self ha hra
        simp [grade_iff, he.1, he.2]
      · simp only [ite_eq_right h]
        split
        · rename_i he
          obtain ⟨hv, hz⟩ := grade_iff.mp he
          exact hs b (fun hb => h (zero_to_saturated hv hz hb).symm)
        · rfl
    _ = _ := (sumOver_single (blocks_nodup w) x a).trans (by
      split
      · rfl
      · exact False.elim (‹¬a ∈ blocks w› (mem_blocks.mpr ha)))

private theorem projected_iterate {w r : Nat} (hw : 1 < w) {s : List Bool} (hs : flags s = r) (j : Nat) :
    let P := (kernel w r).coefficient 0
    let Q := (kernel w r).coefficient 1
    let x := power (fun y => P (Q y)) j (P (Kernel.delta s))
    (∀ a, flags a ≠ r → x a = 0) ∧
      ∀ a, a.length = w → flags a = r → x a = power (hopStep w r) j (Kernel.delta s) a := by
  dsimp only
  induction j with
  | zero =>
    exact ⟨fun _ h => coefficient_zero_empty (by omega) h _, fun a ha hr =>
      zero_on_saturated ha hr _ (fun b h => by
        have hn : b ≠ s := fun he => h ((congrArg flags he).trans hs)
        simp [Kernel.delta, hn])⟩
  | succ j ih =>
    exact ⟨fun _ h => coefficient_zero_empty (by omega) h _, fun _ ha hr =>
      projected_step hw ha hr _ _ ih.1 ih.2⟩

def hopTrace (w r d : Nat) : Int :=
  sumOver (blocks w) fun a =>
    if flags a = r then power (hopStep w r) d (Kernel.delta a) a else 0

theorem leading_eq_hopTrace {w : Nat} (hw : 1 < w) (r D : Nat) :
    leading w r D = hopTrace w r (w*D) := by
  apply sumOver_congr
  intro a hmem
  by_cases ha : flags a = r
  · simpa only [ite_eq_left ha] using (projected_iterate hw ha (w*D)).2 a (mem_blocks.mp hmem) ha
  · rw [ite_eq_right ha]
    generalize w*D = j
    cases j <;> exact coefficient_zero_empty (by omega) ha _

theorem fixed_deficit_hop_differences {w : Nat} (hw : 1 < w) (r D k : Nat) (hk : w*D < k) :
    difference (count w r D) (w*D+1) k = 0 ∧
    difference (count w r D) (w*D) k = hopTrace w r (w*D) := by
  rw [← leading_eq_hopTrace hw]
  exact fixed_deficit_differences (by omega) r D k hk

theorem fixed_deficit_row_differences {w : Nat} (hw : 1 < w) (r D k : Nat) (hk : w*D < k) :
    let C : Nat → Int := fun n => ((rows w r D n).length : Int)
    difference C (w*D+1) k = 0 ∧ difference C (w*D) k = hopTrace w r (w*D) := by
  have he : count w r D = fun n => ((rows w r D n).length : Int) :=
    funext (count_eq_rows w r D)
  simpa only [← he] using fixed_deficit_hop_differences hw r D k hk

end LeanProofs.Research.RobustWindowCapacity.Cyclic
