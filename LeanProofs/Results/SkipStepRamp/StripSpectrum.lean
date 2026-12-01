import LeanProofs.Results.SkipStepRamp.Enumeration
import Lean

namespace LeanProofs.Results.SkipStepRamp

open Lean.Grind

inductive PairMode where
  | a | b | c | d | e
  deriving DecidableEq

namespace PairMode

def pair : PairMode → Int → Int × Int
  | .a, h => (h+2, h)
  | .b, h => (h+1, h)
  | .c, h => (h, h)
  | .d, h => (h, h+1)
  | .e, h => (h, h+2)

def destinations : PairMode → Int → List (PairMode × Int)
  | .a, h => [(.d,h), (.e,h)]
  | .b, h => [(.c,h), (.d,h), (.e,h)]
  | .c, h => [(.b,h-1), (.c,h), (.d,h)]
  | .d, h => [(.a,h-1), (.b,h), (.c,h+1)]
  | .e, h => [(.a,h), (.b,h+1)]

/-- The spatial rows use exactly the original adjacent and skip-step bounds. -/
theorem mem_destinations (m m' : PairMode) (h j : Int) :
    (m', j) ∈ m.destinations h ↔
      let p := m.pair h
      let p' := m'.pair j
      p.2 = p'.1 ∧ p.2 ≤ p'.2+2 ∧ p'.2 ≤ p.2+2 ∧ p.1 ≤ p'.2+1 ∧ p'.2 ≤ p.1+1 := by
  cases m <;> cases m' <;> simp [pair, destinations] <;> omega

end PairMode

structure StripVector (K : Type) where
  a : Nat → K
  b : Nat → K
  c : Nat → K
  d : Nat → K
  e : Nat → K

/-- Mode indices are shifted by one: index `j + 1` is lower height `j`.
The four extra entries are zero because the corresponding pairs cross a wall. -/
structure StripEquations {K : Type} [Field K] (q t : K) (H : Nat) (v : StripVector K) : Prop where
  lowerA : v.a 0 = 0
  lowerB : v.b 0 = 0
  upperD : v.d (H + 1) = 0
  upperE : v.e H = 0
  rowA : ∀ j, 1 ≤ j → j < H → t * v.a j = v.d j + q * v.e j
  rowB : ∀ j, 1 ≤ j → j ≤ H → t * v.b j = v.c j + v.d j + q * v.e j
  rowC : ∀ j, 1 ≤ j → j ≤ H + 1 → t * v.c j = v.b (j - 1) + v.c j + v.d j
  rowD : ∀ j, 1 ≤ j → j ≤ H → t * v.d j = q * v.a (j - 1) + v.b j + v.c (j + 1)
  rowE : ∀ j, 1 ≤ j → j < H → t * v.e j = q * v.a j + v.b (j + 1)

structure SpatialCell (K : Type) where
  prevC : K
  prevB : K
  c : K
  b : K

namespace SpatialCell

variable {K : Type} [Field K]

def a (t : K) (s : SpatialCell K) : K := s.b - s.c / t

def d (t : K) (s : SpatialCell K) : K := (t - 1) * s.c - s.prevB

def e (q t : K) (s : SpatialCell K) : K := (t * s.a t - s.d t) / q

def step (q t : K) (s : SpatialCell K) : SpatialCell K :=
  ⟨s.c, s.b, t * s.d t - s.b - q * (s.prevB - s.prevC / t),
    t * s.e q t - q * s.a t⟩

def fromFloor (q t c b : K) : Nat → SpatialCell K
  | 0 => ⟨0, 0, c, b⟩
  | j + 1 => (fromFloor q t c b j).step q t

end SpatialCell

section Strip

variable {K : Type} [Field K] {q t : K} {H : Nat}

private theorem recover_a {v : StripVector K} (hv : StripEquations q t H v)
    (ht : t ≠ 0) {j : Nat} (hj : 1 ≤ j) (hjH : j < H) :
    v.a j = v.b j - v.c j / t := by
  have hA := hv.rowA j hj hjH
  have hB := hv.rowB j hj (by omega)
  grind

private theorem trace_matches {v : StripVector K} (hv : StripEquations q t H v)
    (ht : t ≠ 0) (hq : q ≠ 0) :
    ∀ k, k < H →
      SpatialCell.fromFloor q t (v.c 1) (v.b 1) k =
        ⟨(if k = 0 then 0 else v.c k), v.b k, v.c (k + 1), v.b (k + 1)⟩ := by
  intro k
  induction k with
  | zero => intro _; simp [SpatialCell.fromFloor, hv.lowerB]
  | succ k ih =>
    intro hk
    have hD := hv.rowD (k+1) (by omega) (by omega)
    have hC := hv.rowC (k+1) (by omega) (by omega)
    have hA := hv.rowA (k+1) (by omega) hk
    have hE := hv.rowE (k+1) (by omega) hk
    have ha := recover_a hv ht (j := k+1) (by omega) hk
    have hp : v.a k = v.b k - (if k = 0 then 0 else v.c k) / t := by
      by_cases he : k = 0
      · subst k; rw [hv.lowerA, hv.lowerB]; grind
      · rw [ite_eq_right he]; exact recover_a hv ht (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hC hD
    have hd : (t - 1) * v.c (k+1) - v.b k = v.d (k+1) := by grind
    have he : (t * v.a (k+1) - v.d (k+1)) / q = v.e (k+1) := by grind
    rw [SpatialCell.fromFloor, ih (by omega)]
    simp only [SpatialCell.step, SpatialCell.d, SpatialCell.a, SpatialCell.e,
      Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false, SpatialCell.mk.injEq, true_and]
    rw [hd, ← hp, ← ha, he]
    exact ⟨by grind, by grind⟩

/-- The finite strip is exactly a fourth-order spatial shooting problem.
Only the two seed values are free at the floor; there are two tests at the ceiling. -/
theorem strip_boundary_shooting (hq : q ≠ 0) (ht : t ≠ 0) (hH : 1 ≤ H) (c b : K) :
    (∃ v : StripVector K, StripEquations q t H v ∧ v.c 1 = c ∧ v.b 1 = b) ↔
      (SpatialCell.fromFloor q t c b H).d t = 0 ∧
      (SpatialCell.fromFloor q t c b (H - 1)).e q t = 0 := by
  constructor
  · rintro ⟨v, hv, rfl, rfl⟩
    have hr := trace_matches hv ht hq (H-1) (by omega)
    have hC := hv.rowC H hH (by omega)
    have hB := hv.rowB H hH (by omega)
    have hU := hv.rowC (H+1) (by omega) (by omega)
    have hD := hv.rowD H hH (by omega)
    have hp : v.a (H-1) = v.b (H-1) - (if H-1 = 0 then 0 else v.c (H-1)) / t := by
      by_cases he : H-1 = 0
      · rw [he, hv.lowerA, hv.lowerB]; grind
      · rw [ite_eq_right he]; exact recover_a hv ht (by omega) (by omega)
    have hs : H - 1 + 1 = H := by omega
    rw [hs] at hr
    have hn : SpatialCell.fromFloor q t (v.c 1) (v.b 1) H =
        (SpatialCell.fromFloor q t (v.c 1) (v.b 1) (H-1)).step q t := by
      rw [← hs]; rfl
    rw [hn, hr]
    simp only [SpatialCell.step, SpatialCell.d, SpatialCell.e, SpatialCell.a]
    rw [hv.upperE] at hB
    rw [hv.upperD] at hU
    constructor <;> grind
  · intro ⟨hd, he⟩
    let s := SpatialCell.fromFloor q t c b
    let v : StripVector K :=
      ⟨(fun | 0 => 0 | j + 1 => (s j).a t),
       (fun | 0 => 0 | j + 1 => (s j).b),
       (fun | 0 => 0 | j + 1 => (s j).c),
       (fun | 0 => 0 | j + 1 => (s j).d t),
       (fun | 0 => 0 | j + 1 => (s j).e q t)⟩
    refine ⟨v, ⟨rfl, rfl, hd, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
    · cases H with
      | zero => omega
      | succ H => exact he
    · intro j hj _
      cases j with
      | zero => omega
      | succ j =>
        change t * (s j).a t = (s j).d t + q * (s j).e q t
        unfold SpatialCell.e
        grind
    · intro j hj _
      cases j with
      | zero => omega
      | succ j =>
        change t * (s j).b = (s j).c + (s j).d t + q * (s j).e q t
        unfold SpatialCell.e SpatialCell.a
        grind
    · intro j hj _
      cases j with
      | zero => omega
      | succ j =>
        cases j with
        | zero =>
          change t * c = 0 + c + ((t - 1) * c - 0)
          grind
        | succ j =>
          change t * (s (j+1)).c = (s j).b + (s (j+1)).c +
            ((t-1) * (s (j+1)).c - (s j).b)
          grind
    · intro j hj _
      cases j with
      | zero => omega
      | succ j =>
        cases j with
        | zero =>
          change t * ((t-1)*c-0) = q*0+b +
            (t*((t-1)*c-0)-b-q*(0-0/t))
          grind
        | succ j =>
          change t * (s (j+1)).d t = q * (s j).a t + (s (j+1)).b +
            (t * (s (j+1)).d t - (s (j+1)).b - q * ((s j).b - (s j).c / t))
          unfold SpatialCell.a
          grind
    · intro j hj _
      cases j with
      | zero => omega
      | succ j =>
        change t * (s j).e q t = q * (s j).a t + (t * (s j).e q t - q * (s j).a t)
        grind

def ZeroOnStrip (H : Nat) (v : StripVector K) : Prop :=
  (∀ j, 1 ≤ j → j < H → v.a j = 0 ∧ v.e j = 0) ∧
  (∀ j, 1 ≤ j → j ≤ H → v.b j = 0 ∧ v.d j = 0) ∧
  (∀ j, 1 ≤ j → j ≤ H + 1 → v.c j = 0)

private theorem zero_trace (q t : K) (k : Nat) :
    SpatialCell.fromFloor q t 0 0 k = ⟨0, 0, 0, 0⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [SpatialCell.fromFloor, ih]
    simp only [SpatialCell.step, SpatialCell.a, SpatialCell.d, SpatialCell.e,
      SpatialCell.mk.injEq, true_and]
    exact ⟨by grind, by grind⟩

private theorem zero_on_strip_iff {v : StripVector K} (hv : StripEquations q t H v)
    (hq : q ≠ 0) (ht : t ≠ 0) (hH : 1 ≤ H) :
    ZeroOnStrip H v ↔ v.c 1 = 0 ∧ v.b 1 = 0 := by
  constructor
  · intro h
    exact ⟨h.2.2 1 (by omega) (by omega), (h.2.1 1 (by omega) hH).1⟩
  · rintro ⟨hc, hb⟩
    have hbc : ∀ j, 1 ≤ j → j ≤ H → v.b j = 0 ∧ v.c j = 0 := by
      intro j hj hJ
      have he := trace_matches hv ht hq (j-1) (by omega)
      rw [hc, hb, zero_trace, show j-1+1 = j by omega] at he
      exact ⟨(congrArg SpatialCell.b he).symm, (congrArg SpatialCell.c he).symm⟩
    have hbd : ∀ j, 1 ≤ j → j ≤ H → v.b j = 0 ∧ v.d j = 0 := by
      intro j hj hJ
      obtain ⟨hbj, hcj⟩ := hbc j hj hJ
      have hp : v.b (j-1) = 0 := by
        by_cases h : j = 1
        · subst j; exact hv.lowerB
        · exact (hbc (j-1) (by omega) (by omega)).1
      have hr := hv.rowC j hj (by omega)
      rw [hcj, hp] at hr
      exact ⟨hbj, by grind⟩
    refine ⟨?_, hbd, ?_⟩
    · intro j hj hJ
      obtain ⟨hbj, hcj⟩ := hbc j hj (by omega)
      have ha := recover_a hv ht hj hJ
      have hh := hv.rowA j hj hJ
      have hd := (hbd j hj (by omega)).2
      rw [hbj, hcj] at ha
      have haz : v.a j = 0 := by grind
      rw [haz, hd] at hh
      exact ⟨haz, by grind⟩
    · intro j hj hJ
      by_cases h : j ≤ H
      · exact (hbc j hj h).2
      · have hh := hv.rowD H hH (by omega)
        have hp : v.a (H-1) = 0 := by
          by_cases he : H = 1
          · subst H; exact hv.lowerA
          · have ha := recover_a hv ht (j := H-1) (by omega) (by omega)
            obtain ⟨hbj, hcj⟩ := hbc (H-1) (by omega) (by omega)
            rw [hbj, hcj] at ha
            grind
        obtain ⟨hbj, hdj⟩ := hbd H hH (by omega)
        rw [show j = H+1 by omega]
        rw [hp, hbj, hdj] at hh
        grind

private def blend (x y : K) (s r : SpatialCell K) : SpatialCell K :=
  ⟨x*s.prevC+y*r.prevC, x*s.prevB+y*r.prevB, x*s.c+y*r.c, x*s.b+y*r.b⟩

private theorem trace_linear (q t x y : K) (j : Nat) :
    SpatialCell.fromFloor q t x y j = blend x y
      (SpatialCell.fromFloor q t 1 0 j) (SpatialCell.fromFloor q t 0 1 j) := by
  induction j with
  | zero =>
    simp only [SpatialCell.fromFloor, blend, SpatialCell.mk.injEq]
    exact ⟨by grind, by grind, by grind, by grind⟩
  | succ j ih =>
    simp only [SpatialCell.fromFloor] at ⊢
    rw [ih]
    simp only [SpatialCell.step, SpatialCell.d, SpatialCell.e, SpatialCell.a, blend,
      SpatialCell.mk.injEq, true_and]
    exact ⟨by grind, by grind⟩

private theorem two_by_two (a b c d : K) :
    (∃ x y, (x ≠ 0 ∨ y ≠ 0) ∧ a*x+b*y = 0 ∧ c*x+d*y = 0) ↔ a*d-b*c = 0 := by
  constructor
  · rintro ⟨x, y, h, h₁, h₂⟩
    have hx : (a*d-b*c)*x = d*(a*x+b*y)-b*(c*x+d*y) := by grind
    have hy : (a*d-b*c)*y = a*(c*x+d*y)-c*(a*x+b*y) := by grind
    rw [h₁, h₂] at hx hy
    grind
  · intro h
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · by_cases hc : c = 0
        · exact ⟨1, 0, Or.inl (Ne.symm Field.zero_ne_one), by grind, by grind⟩
        · exact ⟨-d, c, Or.inr hc, by grind, by grind⟩
      · exact ⟨-b, a, Or.inl (by grind), by grind, by grind⟩
    · exact ⟨-b, a, Or.inr ha, by grind, by grind⟩

/-- The determinant of the two ceiling residuals on the two unit floor seeds. -/
def stripDeterminant (q t : K) (H : Nat) : K :=
  let l := SpatialCell.fromFloor q t 1 0
  let r := SpatialCell.fromFloor q t 0 1
  (l H).d t * (r (H-1)).e q t - (r H).d t * (l (H-1)).e q t

/-- For every positive strip height, the zero set of the boundary determinant is
exactly the nonzero spectrum (at nonzero jump tilt). -/
theorem strip_spectrum_iff (hq : q ≠ 0) (ht : t ≠ 0) (hH : 1 ≤ H) :
    (∃ v : StripVector K, StripEquations q t H v ∧ ¬ ZeroOnStrip H v) ↔
      stripDeterminant q t H = 0 := by
  let l := SpatialCell.fromFloor q t 1 0
  let r := SpatialCell.fromFloor q t 0 1
  change _ ↔ (l H).d t * (r (H-1)).e q t - (r H).d t * (l (H-1)).e q t = 0
  rw [← two_by_two]
  have residual (x y : K) :
      ((SpatialCell.fromFloor q t x y H).d t = 0 ∧
        (SpatialCell.fromFloor q t x y (H-1)).e q t = 0) ↔
      (l H).d t*x+(r H).d t*y = 0 ∧ (l (H-1)).e q t*x+(r (H-1)).e q t*y = 0 := by
    rw [trace_linear q t x y H, trace_linear q t x y (H-1)]
    simp only [l, r, SpatialCell.d, SpatialCell.e, SpatialCell.a, blend]
    constructor <;> rintro ⟨hd, he⟩ <;> exact ⟨by grind, by grind⟩
  constructor
  · rintro ⟨v, hv, hn⟩
    have h := (strip_boundary_shooting hq ht hH (v.c 1) (v.b 1)).mp ⟨v, hv, rfl, rfl⟩
    have hne : v.c 1 ≠ 0 ∨ v.b 1 ≠ 0 := by
      by_cases hc : v.c 1 = 0
      · exact Or.inr fun hb => hn ((zero_on_strip_iff hv hq ht hH).mpr ⟨hc, hb⟩)
      · exact Or.inl hc
    exact ⟨v.c 1, v.b 1, hne, (residual _ _).mp h⟩
  · rintro ⟨x, y, hn, hh⟩
    obtain ⟨v, hv, hx, hy⟩ := (strip_boundary_shooting hq ht hH x y).mpr ((residual _ _).mpr hh)
    refine ⟨v, hv, fun hz => ?_⟩
    obtain ⟨hc, hb⟩ := (zero_on_strip_iff hv hq ht hH).mp hz
    rw [hx] at hc
    rw [hy] at hb
    exact hn.elim (· hc) (· hb)

end Strip

section Bulk

variable {K : Type} [Field K]

def bulkCurve (q t y : K) : K :=
  q * (y^2-2) + (q^2+t*q-t^2*(1+q))*y +
    t^4-t^3-(1+q^2)*t^2+(q^2-1)*t

def bulkB (q t z : K) : K := (t*(t-1)*z+q/t-z^2)/(z+t+q)

private theorem cleared_curve (q t z w : K) (hw : z*w = 1) :
    (q*z^2-(t^2-q^2)*z-t)*(t^2*(t-1)*z+q-t*z^2) +
      (t^3-q^2)*z*(z+t+q) = -t*z^2 * bulkCurve q t (z+w) := by
  unfold bulkCurve
  grind

private theorem cancel_zero {a b : K} (ha : a ≠ 0) (h : a*b = 0) : b = 0 :=
  (Field.of_mul_eq_zero h).resolve_left ha

private theorem mul_nonzero {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a*b ≠ 0 :=
  fun h => hb (cancel_zero ha h)

private theorem plane_eliminate (l n d j t b b₀ : K) (hd : d ≠ 0) (ht : t ≠ 0)
    (hb : t*d*b₀ = n) :
    (t*d*b = n ∧ t*l*b+j = 0) ↔ (b = b₀ ∧ l*n+j*d = 0) := by
  have he (c : K) : l*(t*d*c)+j*d = d*(t*l*c+j) := by grind
  constructor
  · rintro ⟨h, h'⟩
    have hz : (t*d)*(b-b₀) = 0 := by grind
    refine ⟨by have := cancel_zero (mul_nonzero ht hd) hz; grind, ?_⟩
    rw [← h, he, h', Semiring.mul_zero]
  · rintro ⟨rfl, h⟩
    rw [← hb, he] at h
    exact ⟨hb, cancel_zero hd h⟩

private theorem eq_of_mul_sub_eq_zero {a b c : K} (ha : a ≠ 0) (h : a*(b-c) = 0) : b = c := by
  have := cancel_zero ha h
  grind

/-- A unit diagonal-mode plane wave propagates exactly when the reciprocal
bulk curve vanishes. Its adjacent-pair amplitude is forced by the first row. -/
theorem bulk_plane_iff {q t z b : K} (hq : q ≠ 0) (ht : t ≠ 0) (hz : z ≠ 0)
    (hD : z+t+q ≠ 0) :
    (SpatialCell.step q t ⟨1/z, b/z, 1, b⟩ = ⟨1, b, z, z*b⟩) ↔
      b = bulkB q t z ∧ bulkCurve q t (z+1/z) = 0 := by
  let l := q*z^2-(t^2-q^2)*z-t
  let n := t^2*(t-1)*z+q-t*z^2
  let d := z+t+q
  let j := (t^3-q^2)*z
  have hC : t * (SpatialCell.step q t ⟨1/z,b/z,1,b⟩).c * z - t*z^2 = n-t*d*b := by
    simp only [SpatialCell.step, SpatialCell.d, n, d]
    grind
  have hB : t*q*z*((SpatialCell.step q t ⟨1/z,b/z,1,b⟩).b-z*b) = -(t*l*b+j) := by
    simp only [SpatialCell.step, SpatialCell.e, SpatialCell.a, SpatialCell.d, l, j]
    grind
  have hh : l*n+j*d = -t*z^2*bulkCurve q t (z+1/z) :=
    cleared_curve q t z (1/z) (by grind)
  have hb : t*d*bulkB q t z = n := by
    clear hC hB hh
    let u := t*(t-1)*z+q/t-z^2
    calc
      t*d*bulkB q t z = (t*u)*(d*d⁻¹) := by
        change t*d*(u/d) = _
        grind
      _ = n := by
        rw [Field.mul_inv_cancel hD, Semiring.mul_one]
        unfold u n
        grind
  simp only [SpatialCell.step, SpatialCell.mk.injEq, true_and] at ⊢
  change ((SpatialCell.step q t ⟨1/z,b/z,1,b⟩).c = z ∧
    (SpatialCell.step q t ⟨1/z,b/z,1,b⟩).b = z*b) ↔ _
  have equiv : (t*d*b = n ∧ t*l*b+j = 0) ↔
      (b = bulkB q t z ∧ bulkCurve q t (z+1/z) = 0) := by
    rw [plane_eliminate l n d j t b _ hD ht hb, hh]
    have hfac : -t*z^2 ≠ 0 := by
      have hzz := mul_nonzero hz hz
      grind
    constructor
    · exact fun ⟨hb', h⟩ => ⟨hb', cancel_zero hfac h⟩
    · rintro ⟨hb', h⟩
      exact ⟨hb', by rw [h, Semiring.mul_zero]⟩
  rw [← equiv]
  clear hh hb equiv
  constructor
  · rintro ⟨hc, he⟩
    rw [hc] at hC
    rw [he] at hB
    exact ⟨by clear hB; grind, by clear hC; grind⟩
  · rintro ⟨hc, he⟩
    rw [← hc] at hC
    rw [he] at hB
    have hc' : (t*z)*((SpatialCell.step q t ⟨1/z,b/z,1,b⟩).c-z) = 0 := by
      clear hB he hc
      grind
    refine ⟨eq_of_mul_sub_eq_zero (mul_nonzero ht hz) hc', ?_⟩
    apply eq_of_mul_sub_eq_zero (mul_nonzero (mul_nonzero ht hq) hz)
    rw [hB]
    grind

theorem bulk_curve_at_two (q t : K) :
    bulkCurve q t 2 = (t+q+1)*((t-q)*((t-1)^2-2)-q*(t-1)) := by
  unfold bulkCurve
  grind

/-- Matching a unit-slope bulk solution and one decaying mode at the floor
forces the wall shift and the decaying amplitude. -/
theorem floor_match_iff {r b₀ bᵣ b₁ δ u : K} (hr : r ≠ 0) (hb : b₀-bᵣ ≠ 0) :
    (δ-1+u/r = 0 ∧ b₀*(δ-1)+b₁+(u/r)*bᵣ = 0) ↔
      (δ = 1-b₁/(b₀-bᵣ) ∧ u = r*(1-δ)) := by
  constructor
  · rintro ⟨h, h'⟩
    have hc : (b₀-bᵣ)*(δ-1) = -b₁ := by grind
    exact ⟨by grind, by grind⟩
  · rintro ⟨h, h'⟩
    have hu : u/r = 1-δ := by grind
    have hc : (b₀-bᵣ)*(δ-1) = -b₁ := by grind
    rw [hu]
    exact ⟨by grind, by grind⟩

end Bulk

end LeanProofs.Results.SkipStepRamp
