import LeanProofs.Research.GaugePhase.ColorGameSums

namespace LeanProofs.GaugePhase

open Lean.Grind Std
open OrderedRing Field.IsOrdered

namespace FourierMotzkin

private def dot (u v : Fin m → Rat) : Rat := total fun i => u i * v i

private def mix (s t : Rat) (u v : Fin m → Rat) : Fin m → Rat := fun i => s * u i + t * v i

private theorem sum_mix (xs : List α) (s t : Rat) (u v : α → Rat) :
    sum xs (fun i => s * u i + t * v i) = s * sum xs u + t * sum xs v := by
  induction xs with
  | nil => simp [sum, Rat.mul_zero, Rat.zero_add]
  | cons i xs ih =>
    simp only [sum, List.map_cons, List.sum_cons] at *
    grind only

private theorem dot_mix (s t : Rat) (u v z : Fin m → Rat) :
    dot (mix s t u v) z = s * dot u z + t * dot v z := by
  unfold dot total mix
  rw [← sum_mix]
  congr 1
  funext i
  grind only

private def coeff (a : Fin m → Fin n → Rat) (w : Fin m → Rat) (j : Fin n) : Rat :=
  dot w fun i => a i j

private def value (a : Fin m → Fin n → Rat) (b w : Fin m → Rat)
    (cols : List (Fin n)) (x : Fin n → Rat) :=
  dot w b + sum cols (fun j => coeff a w j * x j)

private theorem value_mix (a : Fin m → Fin n → Rat) (b : Fin m → Rat)
    (cols : List (Fin n)) (x : Fin n → Rat) (s t : Rat) (u v : Fin m → Rat) :
    value a b (mix s t u v) cols x = s * value a b u cols x + t * value a b v cols x := by
  unfold value coeff
  simp only [dot_mix]
  have eqn : (fun j => (s * dot u (fun i => a i j) + t * dot v (fun i => a i j)) * x j) =
      (fun j => s * (dot u (fun i => a i j) * x j) + t * (dot v (fun i => a i j) * x j)) := by
    funext j
    grind only
  rw [eqn, sum_mix]
  grind only

private theorem between (lo hi : List Rat) (h : ∀ l ∈ lo, ∀ u ∈ hi, l ≤ u) :
    ∃ t : Rat, (∀ l ∈ lo, l ≤ t) ∧ (∀ u ∈ hi, t ≤ u) := by
  by_cases hl : lo = []
  · subst lo
    by_cases hu : hi = []
    · subst hi
      exact ⟨0, by simp, by simp⟩
    · exact ⟨hi.minOn id hu, by simp, fun _ hu => List.apply_minOn_le_of_mem (f := id) hu⟩
  · exact ⟨lo.maxOn id hl, fun _ hx => List.le_apply_maxOn_of_mem (f := id) hx, h _ List.maxOn_mem⟩

private theorem threshold_order {p q a b : Rat} (hp : 0 < p) (hq : q < 0)
    (h : 0 ≤ (-q) * a + p * b) : -a / p ≤ -b / q := by
  have ep : (-a / p) * p = -a := Field.div_mul_cancel (by grind)
  have eq : (-b / q) * q = -b := Field.div_mul_cancel (by grind)
  let d := (-b / q) - (-a / p)
  have he : (p * (-q)) * d = (-q) * a + p * b := by
    dsimp [d]
    grind only
  exact Classical.byContradiction fun hn => by
    have hd : d < 0 := by dsimp [d]; grind only
    have hneg := mul_neg_of_pos_of_neg (mul_pos hp (show 0 < -q by grind)) hd
    grind only

private theorem lift_coordinate (rows : List α) (c v : α → Rat)
    (zero : ∀ r ∈ rows, c r = 0 → 0 ≤ v r)
    (pairs : ∀ r ∈ rows, ∀ s ∈ rows, 0 < c r → c s < 0 →
      0 ≤ (-c s) * v r + c r * v s) :
    ∃ t : Rat, ∀ r ∈ rows, 0 ≤ v r + c r * t := by
  let cut (r : α) := -(v r) / c r
  let lower := rows.filter fun r => decide (0 < c r)
  let upper := rows.filter fun r => decide (c r < 0)
  obtain ⟨t, htlo, hthi⟩ := between (lower.map cut) (upper.map cut) (by
    intro l hl u hu
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hu
    obtain ⟨hr, hp⟩ := List.mem_filter.mp hr
    obtain ⟨hs, hq⟩ := List.mem_filter.mp hs
    exact threshold_order (of_decide_eq_true hp) (of_decide_eq_true hq)
      (pairs r hr s hs (of_decide_eq_true hp) (of_decide_eq_true hq)))
  refine ⟨t, fun r hr => ?_⟩
  by_cases hz : c r = 0
  · simpa [hz, Rat.zero_mul, Rat.add_zero] using zero r hr hz
  have hcut : cut r * c r = -(v r) := Field.div_mul_cancel hz
  by_cases hp : 0 < c r
  · have hm : r ∈ lower := List.mem_filter.mpr ⟨hr, by simpa using hp⟩
    have h := htlo _ (List.mem_map_of_mem hm)
    have := mul_le_mul_of_nonneg_right h (show 0 ≤ c r by grind)
    grind only
  · have hq : c r < 0 := by grind
    have hm : r ∈ upper := List.mem_filter.mpr ⟨hr, by simpa using hq⟩
    have h := hthi _ (List.mem_map_of_mem hm)
    have := mul_le_mul_of_nonneg_right h (show 0 ≤ -c r by grind)
    grind only

private def Admissible (a : Fin m → Fin n → Rat) (cols : List (Fin n)) (w : Fin m → Rat) :=
  (∀ i, 0 ≤ w i) ∧ ∀ j, j ∉ cols → coeff a w j = 0

/-- Each projected row stores its multipliers on the original rows. Coefficients
on previously eliminated columns vanish, so a negative constant in the final
projection certifies infeasibility of the original system. -/
private theorem eliminate (a : Fin m → Fin n → Rat) (b : Fin m → Rat)
    (cols : List (Fin n)) (unique : cols.Nodup) (rows : List (Fin m → Rat))
    (ok : ∀ w ∈ rows, Admissible a cols w) :
    (∃ x, ∀ w ∈ rows, 0 ≤ value a b w cols x) ∨
    ∃ w, (∀ i, 0 ≤ w i) ∧ (∀ j, coeff a w j = 0) ∧ dot w b < 0 := by
  induction cols generalizing rows with
  | nil =>
    by_cases feasible : ∀ w ∈ rows, 0 ≤ dot w b
    · left
      exact ⟨fun _ => 0, fun w hw => by simpa [value, sum, Rat.add_zero] using feasible w hw⟩
    · right
      obtain ⟨w, hw⟩ := Classical.not_forall.mp feasible
      obtain ⟨hw, hn⟩ := Classical.not_imp.mp hw
      exact ⟨w, (ok w hw).1, fun j => (ok w hw).2 j (by simp), by grind⟩
  | cons k js ih =>
    let c (w : Fin m → Rat) := coeff a w k
    let pos := rows.filter fun w => decide (0 < c w)
    let neg := rows.filter fun w => decide (c w < 0)
    let flat := rows.filter fun w => decide (c w = 0)
    let cancel (u v : Fin m → Rat) := mix (-(c v)) (c u) u v
    let projected := flat ++ pos.flatMap (fun u => neg.map (cancel u))
    have valid : ∀ w ∈ projected, Admissible a js w := by
      intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · obtain ⟨hw, hz⟩ := List.mem_filter.mp hw
        refine ⟨(ok w hw).1, fun j hj => ?_⟩
        by_cases he : j = k
        · subst j
          exact of_decide_eq_true hz
        · exact (ok w hw).2 j (by simp [he, hj])
      · obtain ⟨u, hu, hwu⟩ := List.mem_flatMap.mp hw
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hwu
        obtain ⟨hu, hup⟩ := List.mem_filter.mp hu
        obtain ⟨hv, hvn⟩ := List.mem_filter.mp hv
        have hp : 0 < c u := of_decide_eq_true hup
        have hn : c v < 0 := of_decide_eq_true hvn
        constructor
        · intro i
          have hl := mul_nonneg (show 0 ≤ -(c v) by grind) ((ok u hu).1 i)
          have hr := mul_nonneg (show 0 ≤ c u by grind) ((ok v hv).1 i)
          dsimp [cancel, mix]
          grind only
        · intro j hj
          change dot (mix _ _ _ _) _ = 0
          rw [dot_mix]
          change -(c v) * coeff a u j + c u * coeff a v j = 0
          by_cases he : j = k
          · subst j
            change -(c v) * c u + c u * c v = 0
            grind only
          · have hj' : j ∉ k :: js := by simp [he, hj]
            rw [(ok u hu).2 j hj', (ok v hv).2 j hj']
            grind only
    rcases ih (List.nodup_cons.mp unique).2 projected valid with ⟨x, hx⟩ | bad
    · left
      let v (w : Fin m → Rat) := value a b w js x
      obtain ⟨t, ht⟩ := lift_coordinate rows c v (by
        intro w hw hz
        exact hx w (List.mem_append_left _ (List.mem_filter.mpr ⟨hw, by simpa using hz⟩))) (by
        intro u hu w hw hp hn
        have hpu : u ∈ pos := List.mem_filter.mpr ⟨hu, by simpa using hp⟩
        have hnw : w ∈ neg := List.mem_filter.mpr ⟨hw, by simpa using hn⟩
        have hmem : cancel u w ∈ projected := List.mem_append_right _
          (List.mem_flatMap.mpr ⟨u, hpu, List.mem_map_of_mem hnw⟩)
        simpa only [cancel, value_mix, v] using hx _ hmem)
      let y (j : Fin n) := if j = k then t else x j
      refine ⟨y, fun w hw => ?_⟩
      have replaceTail : sum js (fun j => coeff a w j * y j) =
          sum js (fun j => coeff a w j * x j) := by
        unfold sum
        rw [List.map_congr_left (g := fun j => coeff a w j * x j) (by
          intro j hj
          have ne : j ≠ k := fun h => (List.nodup_cons.mp unique).1 (h ▸ hj)
          simp [y, ne])]
      have hy : value a b w (k :: js) y = v w + c w * t := by
        change dot w b + (coeff a w k * y k + sum js (fun j => coeff a w j * y j)) = _
        rw [replaceTail]
        simp only [v, value, c, y, ↓reduceIte]
        grind only
      rw [hy]
      exact ht w hw
    · exact Or.inr bad

private def unit (i j : Fin m) : Rat := if j = i then 1 else 0

private theorem dot_unit (i : Fin m) (f : Fin m → Rat) : dot (unit i) f = f i := by
  unfold dot
  rw [← GameSum.pick f i]
  congr 1
  funext j
  by_cases he : j = i <;> simp [unit, he, Rat.one_mul, Rat.zero_mul]

end FourierMotzkin

open FourierMotzkin in
/-- Rational affine Farkas alternative for unrestricted variables, including empty dimensions. -/
theorem farkas {m n : Nat} (a : Fin m → Fin n → Rat) (b : Fin m → Rat) :
    (∃ x : Fin n → Rat, ∀ i, 0 ≤ b i + total (fun j => a i j * x j)) ∨
    (∃ w : Fin m → Rat, (∀ i, 0 ≤ w i) ∧
      (∀ j, total (fun i => w i * a i j) = 0) ∧ total (fun i => w i * b i) < 0) := by
  let rows := (List.finRange m).map unit
  have ok : ∀ w ∈ rows, Admissible a (List.finRange n) w := by
    intro w hw
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    exact ⟨fun j => by unfold unit; split <;> decide, fun j hj => absurd (List.mem_finRange j) hj⟩
  rcases eliminate a b _ (List.nodup_finRange n) rows ok with ⟨x, hx⟩ | h
  · refine Or.inl ⟨x, fun i => ?_⟩
    simpa only [value, coeff, dot_unit, total] using hx _ (List.mem_map_of_mem (List.mem_finRange i))
  · exact Or.inr h

end LeanProofs.GaugePhase
