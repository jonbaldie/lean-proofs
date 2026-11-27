import Lean

namespace FourIntervals
open Lean.Grind Std

/-- Each row is a parameter, each column a generating ray. -/
abbrev Cone := Fin 7 → Nat → Int

def replace {α : Type u} (f : Nat → α) (i : Nat) (v : α) (k : Nat) : α :=
  if k = i then v else f k

def child (c : Cone) (i j : Nat) (p q : Nat) : Cone :=
  fun row => replace (c row) i ((p : Int) * c row i + (q : Int) * c row j)

attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type u} [Field K]

def total (f : Nat → K) : Nat → K
  | 0 => 0
  | n+1 => f n + total f n

private theorem total_congr {f g : Nat → K} (h : ∀ k, f k = g k) (n : Nat) :
    total f n = total g n := by rw [show f = g from funext h]

private theorem total_replace (f : Nat → K) (i n : Nat) (v : K) (hi : i < n) :
    total (replace f i v) n = total f n + (v - f i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : n = i
    · subst n
      have aux (m : Nat) (hm : m ≤ i) : total (replace f i v) m = total f m := by
        induction m with
        | zero => rfl
        | succ k ih =>
          rw [total, total, ih (by omega)]
          simp [replace, show k ≠ i by omega]
      simp [total, replace, aux i (Nat.le_refl i)]
      grind
    · simp [total, replace, he, ih (by omega), Semiring.add_assoc]

def value (c : Cone) (s : Nat → K) (r : Fin 7) : K :=
  total (fun k => (c r k : K) * s k) 6

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

def InCone (c : Cone) (point : Fin 7 → K) : Prop :=
  ∃ s : Nat → K, (∀ k, 0 ≤ s k) ∧ ∀ r, value c s r = point r

private theorem child_value (c : Cone) (s : Nat → K) (i j p q : Nat)
    (hi : i < 6) (hj : j < 6) (hne : i ≠ j)
    (u : K) (hu : u * (p : K) = s i) (r : Fin 7) :
    value (child c i j p q) (replace (replace s i u) j (s j - u * (q : K))) r =
      value c s r := by
  let f (k : Nat) := (c r k : K) * s k
  let v := ((p : K) * (c r i : K) + (q : K) * (c r j : K)) * u
  let w := (c r j : K) * (s j - u * (q : K))
  unfold value
  calc
    _ = total (replace (replace f i v) j w) 6 := by
      apply total_congr
      intro k
      by_cases h : k = i
      · subst k
        simp [child, replace, hne, v, Ring.intCast_add, Ring.intCast_mul,
          Ring.intCast_natCast]
      · by_cases h' : k = j
        · subst k; simp [child, replace, h, w]
        · simp [child, replace, h, h', f]
    _ = _ := by
      rw [total_replace _ j 6 w hj, total_replace f i 6 v hi]
      simp [replace, Ne.symm hne, v, w, f]
      grind

private theorem in_child (c : Cone) (s : Nat → K) (hs : ∀ k, 0 ≤ s k)
    (i j p q : Nat) (hi : i < 6) (hj : j < 6) (hne : i ≠ j)
    (u : K) (hu : 0 ≤ u) (hp : u * (p : K) = s i) (hq : u * (q : K) ≤ s j) :
    InCone (child c i j p q) (value c s) := by
  refine ⟨replace (replace s i u) j (s j - u * (q : K)), ?_, child_value c s i j p q hi hj hne u hp⟩
  intro k
  simp only [replace]
  split
  · grind
  · split <;> first | exact hu | exact hs k

/-- Cutting a two-ray face at p times its first ray plus q times its second
    gives two cones whose union covers the parent, including its boundary. -/
theorem split_covers (c : Cone) {point : Fin 7 → K} (h : InCone c point)
    {i j p q : Nat} (hi : i < 6) (hj : j < 6) (hne : i ≠ j)
    (hp : 0 < p) (hq : 0 < q) :
    InCone (child c i j p q) point ∨ InCone (child c j i q p) point := by
  obtain ⟨s, hs, he⟩ := h
  rw [← funext he]
  have hp' : 0 < (p : K) := by simpa [Semiring.natCast_zero] using (OrderedRing.natCast_lt_natCast_of_lt (R := K) 0 p hp)
  have hq' : 0 < (q : K) := by simpa [Semiring.natCast_zero] using (OrderedRing.natCast_lt_natCast_of_lt (R := K) 0 q hq)
  let u := s i * (p : K)⁻¹
  let v := s j * (q : K)⁻¹
  have hn (w t : K) (hw : 0 ≤ w) (ht : 0 < t) : 0 ≤ w * t⁻¹ :=
    OrderedRing.mul_nonneg hw (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr ht))
  have cancel (w t : K) (ht : 0 < t) : w * t⁻¹ * t = w := by
    rw [Semiring.mul_assoc, Field.inv_mul_cancel (Preorder.ne_of_gt ht), Semiring.mul_one]
  rcases le_total (a := u) (b := v) with h | h
  · left
    apply in_child c s hs i j p q hi hj hne u (hn _ _ (hs i) hp') (cancel _ _ hp')
    exact (Field.IsOrdered.le_mul_inv_iff_mul_le _ _ hq').mp h
  · right
    apply in_child c s hs j i q p hj hi (Ne.symm hne) v (hn _ _ (hs j) hq') (cancel _ _ hq')
    exact (Field.IsOrdered.le_mul_inv_iff_mul_le _ _ hp').mp h

end FourIntervals
