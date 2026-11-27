import LeanProofs.Research.GaussianMidpoint.Mass
import LeanProofs.Research.GaussianMidpoint.Normalization

namespace ReeveTails

open GaussianMidpoint (dyadic dyadic_pos dyadic_add dyadic_antitone dyadic_cancel
  geometric_mass_bound MassEmbedding IsMassSup)
open Lean.Grind Std

variable {Point : Type}

def rowCost (cost : Point → Nat) (r : List Point) : Nat := (r.map cost).sum

def signedDyadic (n : Int) : Rat := (1 / 2 : Rat) ^ n

theorem signedDyadic_pos (n : Int) : 0 < signedDyadic n :=
  Rat.zpow_pos (by grind)

theorem signedDyadic_add (n k : Int) :
    signedDyadic (n+k) = signedDyadic n * signedDyadic k :=
  Rat.zpow_add (by grind) n k

@[simp] theorem signedDyadic_nat (n : Nat) : signedDyadic (n : Int) = dyadic n := rfl

def rowWeight (energy : Point → Int) (r : List Point) : Rat :=
  signedDyadic (r.map energy).sum

def partialMass (energy : Point → Int) (rows : List (List Point)) : Rat :=
  (rows.map (rowWeight energy)).sum

theorem partialMass_nonneg (energy : Point → Int) (rows : List (List Point)) :
    0 ≤ partialMass energy rows := by
  induction rows with
  | nil => exact Rat.le_refl
  | cons r rows ih =>
    change 0 ≤ signedDyadic (r.map energy).sum + partialMass energy rows
    have := signedDyadic_pos (r.map energy).sum
    grind

def FiniteMass (energy : Point → Int) (fiber : List Point → Prop) (q : Rat) : Prop :=
  ∃ rows : List (List Point), rows.Nodup ∧ (∀ r ∈ rows, fiber r) ∧ partialMass energy rows = q

theorem finite_zero (energy : Point → Int) (fiber : List Point → Prop) :
    FiniteMass energy fiber 0 :=
  ⟨[], by simp, by simp, rfl⟩

theorem finite_single {energy : Point → Int} {fiber : List Point → Prop}
    {r : List Point} (hr : fiber r) : FiniteMass energy fiber (rowWeight energy r) :=
  ⟨[r], by simp, by simpa using hr, by simp [partialMass, Rat.add_zero]⟩

private theorem sum_le {rows : List Point} {f g : Point → Rat}
    (h : ∀ r ∈ rows, f r ≤ g r) : (rows.map f).sum ≤ (rows.map g).sum := by
  induction rows with
  | nil => exact Rat.le_refl
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hr := h r (by simp)
    have hs := ih (fun x hx => h x (by simp [hx]))
    grind

private theorem sum_scale (rows : List Point) (f : Point → Rat) (a : Rat) :
    (rows.map (fun r => a * f r)).sum = a * (rows.map f).sum := by
  induction rows with
  | nil => simp
  | cons _ _ ih => simp [ih, Rat.mul_add]

theorem int_rowCost (cost : Point → Nat) (r : List Point) :
    (r.map (fun p => (cost p : Int))).sum = (rowCost cost r : Int) := by
  induction r with
  | nil => rfl
  | cons p r ih =>
    change (cost p : Int) + (r.map (fun p => (cost p : Int))).sum =
      ((cost p + rowCost cost r : Nat) : Int)
    rw [ih, Int.natCast_add]

def coordinateSize (encode : Point → List Int) (p : Point) : Nat :=
  ((encode p).map Int.natAbs).sum

theorem rowCost_majorant {size cost : Point → Nat} {r : List Point}
    (h : ∀ p ∈ r, size p ≤ cost p) : rowCost size r ≤ rowCost cost r := by
  induction r with
  | nil => exact Nat.le_refl _
  | cons p r ih =>
    exact Nat.add_le_add (h p (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem rowCost_penalty {size cost : Point → Nat} {r : List Point} {k : Nat}
    (h : ∀ p ∈ r, size p ≤ cost p) (hp : ∃ p ∈ r, k + size p ≤ cost p) :
    k + rowCost size r ≤ rowCost cost r := by
  induction r with
  | nil => simp at hp
  | cons p r ih =>
    obtain ⟨q, hq, hcost⟩ := hp
    rcases List.mem_cons.mp hq with he | hq
    · subst q
      have htail := rowCost_majorant (r := r) (fun x hx => h x (by simp [hx]))
      change k + (size p + rowCost size r) ≤ cost p + rowCost cost r
      omega
    · have htail := ih (fun x hx => h x (by simp [hx])) ⟨q, hq, hcost⟩
      have hp := h p (by simp)
      change k + (size p + rowCost size r) ≤ cost p + rowCost cost r
      omega

private theorem geometric_row_bound (encode : Point → List Int)
    (injective : ∀ x y, encode x = encode y → x = y)
    (length_three : ∀ p, (encode p).length = 3) {rows : List (List Point)} {m : Nat}
    (distinct : rows.Nodup) (length_m : ∀ r ∈ rows, r.length = m) :
    (rows.map (fun r => dyadic (rowCost (coordinateSize encode) r))).sum ≤ (4 : Rat)^(3*m) := by
  have nodup : (rows.map (List.map encode)).Nodup := List.pairwise_map.mpr
    (distinct.imp (fun h e => h ((List.map_inj_right injective).mp e)))
  have lengths : ∀ r ∈ rows.map (List.map encode), r.length = m := by
    intro r hr
    obtain ⟨r, hrow, rfl⟩ := List.mem_map.mp hr
    simpa using length_m r hrow
  have widths : ∀ r ∈ rows.map (List.map encode), ∀ p ∈ r, p.length = 3 := by
    intro r hr p hp
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hr
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hp
    exact length_three p
  have flatten (r : List Point) :
      (((r.map encode).flatten).map Int.natAbs).sum = rowCost (coordinateSize encode) r := by
    induction r with
    | nil => rfl
    | cons p r ih =>
      simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append_nat]
      change coordinateSize encode p + (((r.map encode).flatten).map Int.natAbs).sum =
        coordinateSize encode p + rowCost (coordinateSize encode) r
      rw [ih]
  simpa only [List.map_map, Function.comp_def, flatten] using
    geometric_mass_bound (rows.map (List.map encode)) m 3 nodup lengths widths

theorem finite_mass_bound (encode : Point → List Int)
    (injective : ∀ x y, encode x = encode y → x = y)
    (length_three : ∀ p, (encode p).length = 3)
    {energy : Point → Int} {fiber : List Point → Prop} {m : Nat} {a q : Rat}
    (ha : 0 ≤ a) (length_m : ∀ r, fiber r → r.length = m)
    (majorant : ∀ r, fiber r →
      rowWeight energy r ≤ a * dyadic (rowCost (coordinateSize encode) r))
    (hq : FiniteMass energy fiber q) : q ≤ a * (4 : Rat)^(3*m) := by
  obtain ⟨rows, hd, hf, rfl⟩ := hq
  have h := sum_le (fun r hr => majorant r (hf r hr))
  rw [sum_scale] at h
  exact Rat.le_trans h (Rat.mul_le_mul_of_nonneg_left
    (geometric_row_bound encode injective length_three hd (fun r hr => length_m r (hf r hr))) ha)

theorem bounded_mass_of_majorant (encode : Point → List Int)
    (injective : ∀ x y, encode x = encode y → x = y)
    (length_three : ∀ p, (encode p).length = 3)
    {energy : Point → Int} {fiber : List Point → Prop} {m : Nat} {q : Rat}
    (length_m : ∀ r, fiber r → r.length = m)
    (majorant : ∀ p, (coordinateSize encode p : Int) ≤ energy p)
    (hq : FiniteMass energy fiber q) : q ≤ (4 : Rat)^(3*m) := by
  have h := finite_mass_bound encode injective length_three
    (a := 1) (Rat.le_of_lt (by decide)) length_m (fun r _ => by
      rw [Rat.one_mul, rowWeight]
      have hn : ∀ p, 0 ≤ energy p := fun p => by have := majorant p; omega
      let cost (p : Point) := (energy p).toNat
      have hc (p : Point) : (cost p : Int) = energy p := Int.toNat_of_nonneg (hn p)
      have hs : r.map energy = r.map (fun p => (cost p : Int)) :=
        List.map_inj_left.mpr (fun p _ => (hc p).symm)
      rw [hs, int_rowCost, signedDyadic_nat]
      apply dyadic_antitone (rowCost_majorant (fun p _ => ?_))
      have hp := majorant p
      rw [← hc p] at hp
      omega) hq
  simpa only [Rat.one_mul] using h


theorem signedDyadic_strictAnti {j k : Int} (h : j < k) :
    signedDyadic k < signedDyadic j := by
  have hn : 0 ≤ k-j-1 := by omega
  have hk : k = j + (((k-j-1).toNat + 1 : Nat) : Int) := by omega
  have hhalf : dyadic 1 < 1 := by unfold dyadic; grind
  have hpower := lt_of_le_of_lt
    (dyadic_antitone (show 1 ≤ (k-j-1).toNat + 1 by omega)) hhalf
  calc
    signedDyadic k =
        signedDyadic j * dyadic ((k-j-1).toNat + 1) := by
          conv => lhs; rw [hk, signedDyadic_add, signedDyadic_nat]
    _ < signedDyadic j * 1 := Rat.mul_lt_mul_of_pos_left hpower (signedDyadic_pos _)
    _ = signedDyadic j := Rat.mul_one _

theorem signedDyadic_antitone {j k : Int} (h : j ≤ k) :
    signedDyadic k ≤ signedDyadic j := by
  rcases Int.lt_or_eq_of_le h with h | rfl
  · exact Rat.le_of_lt (signedDyadic_strictAnti h)
  · exact Rat.le_refl

/-- The signed baseline is constant on the fiber. Encoding a physical point by its
offset from the center gives a uniform summability bound in those coordinates. -/
theorem affine_mass_bound (encode : Point → List Int)
    (injective : ∀ x y, encode x = encode y → x = y)
    (length_three : ∀ p, (encode p).length = 3)
    {energy : Point → Int} {fiber : List Point → Prop} {m c : Nat} {B : Int} {q : Rat}
    (length_m : ∀ r, fiber r → r.length = m)
    (penalty : ∀ r, fiber r →
      B + ((c + 2*(3*m) + rowCost (coordinateSize encode) r : Nat) : Int) ≤ (r.map energy).sum)
    (hq : FiniteMass energy fiber q) : q ≤ signedDyadic (B + (c : Int)) := by
  have h := finite_mass_bound encode injective length_three
    (Rat.le_of_lt (signedDyadic_pos (B + ((c+2*(3*m) : Nat) : Int))))
    length_m (fun r hr => by
      unfold rowWeight
      rw [← signedDyadic_nat (rowCost (coordinateSize encode) r), ← signedDyadic_add,
        Int.add_assoc, ← Int.natCast_add]
      exact signedDyadic_antitone (penalty r hr)) hq
  rw [Int.natCast_add, ← Int.add_assoc, signedDyadic_add, signedDyadic_nat,
    Rat.mul_assoc, dyadic_cancel, Rat.mul_one] at h
  exact h

theorem affine_gap (b : Nat) {Bmid Bleft Bright : Int}
    (heq : Bleft + Bright = 2 * Bmid) :
    signedDyadic (Bmid + (b+5 : Nat)) * signedDyadic (Bmid + (b+5 : Nat)) <
      dyadic b * (signedDyadic (Bleft + 2) * signedDyadic (Bright + 6)) := by
  rw [← signedDyadic_nat b, ← signedDyadic_add, ← signedDyadic_add, ← signedDyadic_add]
  apply signedDyadic_strictAnti
  omega

section OrderedMass

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem sup_defect {ι : Rat → R} (e : MassEmbedding ι)
    {M L U : Rat → Prop} {mid left right scale : R}
    (sm : IsMassSup (fun q => scale * ι q) M mid)
    (sl : IsMassSup (fun q => scale * ι q) L left)
    (sr : IsMassSup (fun q => scale * ι q) U right)
    {c a b d : Rat} (hs : 0 < scale) (d0 : 0 < d) (zero_mem : M 0)
    (bound : ∀ q, M q → q ≤ c) (ha : L a) (hb : U b) (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (gap : c * c < d * (a * b)) :
    mid * mid < ι d * (left * right) := by
  have hm0 := sm.upper 0 zero_mem
  rw [e.zero, Semiring.mul_zero] at hm0
  have hmc := sm.least (scale * ι c) (fun q hq =>
    OrderedRing.mul_le_mul_of_nonneg_left (e.le (bound q hq)) (le_of_lt hs))
  have ha0 := e.le a0
  have hb0 := e.le b0
  have hd0 := e.lt d0
  rw [e.zero] at ha0 hb0 hd0
  have hsa0 := OrderedRing.mul_nonneg (le_of_lt hs) ha0
  have hsb0 := OrderedRing.mul_nonneg (le_of_lt hs) hb0
  have hl := sl.upper a ha
  have hr := sr.upper b hb
  have hg := e.lt gap
  rw [e.mul, e.mul, e.mul] at hg
  have hscaled := OrderedRing.mul_lt_mul_of_pos_left hg (OrderedRing.mul_pos hs hs)
  have hbridge : (scale * ι c) * (scale * ι c) <
      ι d * ((scale * ι a) * (scale * ι b)) := by
    grind only [CommRing.mul_comm, Semiring.mul_assoc]
  exact lt_of_le_of_lt
    (le_trans (OrderedRing.mul_le_mul_of_nonneg_right hmc hm0)
      (OrderedRing.mul_le_mul_of_nonneg_left hmc (le_trans hm0 hmc))) <|
    lt_of_lt_of_le hbridge <| OrderedRing.mul_le_mul_of_nonneg_left
      (le_trans (OrderedRing.mul_le_mul_of_nonneg_right hl hsb0)
        (OrderedRing.mul_le_mul_of_nonneg_left hr (le_trans hsa0 hl))) (le_of_lt hd0)

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem normalized_row {ι : Rat → R} (e : MassEmbedding ι)
    (s : R) (energy : Point → Int) (r : List Point) :
    (r.map (fun p => s * ι (signedDyadic (energy p)))).prod =
      s^r.length * ι (rowWeight energy r) := by
  induction r with
  | nil =>
    simp [rowWeight, signedDyadic, e.one, Semiring.pow_zero, Semiring.one_mul]
  | cons p r ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih, Semiring.pow_succ]
    change _ = _ * ι (signedDyadic (energy p + (r.map energy).sum))
    rw [signedDyadic_add, e.mul]
    unfold rowWeight
    grind only [CommRing.mul_comm, Semiring.mul_assoc]

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem normalized_partial {ι : Rat → R} (e : MassEmbedding ι)
    (s : R) (energy : Point → Int) (m : Nat) (rows : List (List Point))
    (hm : ∀ r ∈ rows, r.length = m) :
    (rows.map (fun r => (r.map (fun p => s * ι (signedDyadic (energy p)))).prod)).sum =
      s^m * ι (partialMass energy rows) := by
  induction rows with
  | nil => simp [partialMass, e.zero, Semiring.mul_zero]
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [normalized_row e, hm r (by simp), ih (fun x hx => hm x (by simp [hx]))]
    change _ = s^m * ι (rowWeight energy r + partialMass energy rs)
    rw [e.add, Semiring.left_distrib]

end OrderedMass

end ReeveTails
