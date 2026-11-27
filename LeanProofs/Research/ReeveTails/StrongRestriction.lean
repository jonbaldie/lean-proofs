import LeanProofs.Research.ReeveTails.Tropical
import LeanProofs.Research.ReeveTails.ParityEnvelope

namespace ReeveTails.Planar

def ratPoint (p : Vec) : Rat × Rat := (p.1, p.2)

def ratBlend (t : Rat) (p q : Rat × Rat) : Rat × Rat :=
  (t * p.1 + (1 - t) * q.1, t * p.2 + (1 - t) * q.2)

def ratSquaredDistance (p q : Rat × Rat) : Rat :=
  (p.1 - q.1)^2 + (p.2 - q.2)^2

def OneStrongConvex (φ : Rat × Rat → Rat) : Prop :=
  ∀ p q t, 0 ≤ t → t ≤ 1 →
    φ (ratBlend t p q) + t * (1 - t) * ratSquaredDistance p q ≤
      t * φ p + (1 - t) * φ q

private theorem blend_le {φ : Rat × Rat → Rat} (hφ : OneStrongConvex φ)
    (p q : Rat × Rat) {t : Rat} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    φ (ratBlend t p q) ≤ t * φ p + (1 - t) * φ q := by
  have hdist : 0 ≤ ratSquaredDistance p q := by
    unfold ratSquaredDistance
    exact Rat.add_nonneg Lean.Grind.OrderedRing.sq_nonneg Lean.Grind.OrderedRing.sq_nonneg
  have hgain := Rat.mul_nonneg (Rat.mul_nonneg ht (show 0 ≤ 1 - t by grind)) hdist
  exact Rat.le_trans (by grind) (hφ p q t ht ht')

private theorem weighted_jensen {φ : Rat × Rat → Rat} (hφ : OneStrongConvex φ)
    {E : Vec → Nat} (hE : ∀ p, φ (ratPoint p) = (E p : Rat))
    (points : List (Nat × Vec)) :
    ∃ q : Rat × Rat, (weight points : Rat) * q.1 = (weightedX points : Rat) ∧
      (weight points : Rat) * q.2 = (weightedY points : Rat) ∧
      (weight points : Rat) * φ q ≤ (weightedEnergy E points : Rat) := by
  induction points with
  | nil => exact ⟨(0, 0), by simp [weight, weightedX, weightedY, weightedEnergy]⟩
  | cons entry rest ih =>
    obtain ⟨n, p⟩ := entry
    obtain ⟨q, hx, hy, hcost⟩ := ih
    let w : Rat := weight rest
    let W : Rat := (n : Rat) + w
    have hn : 0 ≤ (n : Rat) := Rat.natCast_nonneg
    have hw : 0 ≤ w := Rat.natCast_nonneg
    have hW : 0 ≤ W := Rat.add_nonneg hn hw
    change w * q.1 = _ at hx
    change w * q.2 = _ at hy
    change w * φ q ≤ _ at hcost
    simp only [weight, weightedEnergy, weightedX, weightedY, List.map_cons, List.sum_cons,
      Rat.natCast_add, Rat.natCast_mul, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast]
    change ∃ r : Rat × Rat, W * r.1 = (n : Rat) * p.1 + (weightedX rest : Rat) ∧
      W * r.2 = (n : Rat) * p.2 + (weightedY rest : Rat) ∧
      W * φ r ≤ (n : Rat) * E p + (weightedEnergy E rest : Rat)
    by_cases hzero : W = 0
    · have hsum : (n : Rat) + w = 0 := hzero
      have hn0 : (n : Rat) = 0 := by grind
      have hw0 : w = 0 := by grind
      rw [hw0] at hx hy hcost
      exact ⟨q, by simpa [hzero, hn0, Rat.zero_add] using hx,
        by simpa [hzero, hn0, Rat.zero_add] using hy, by simpa [hzero, hn0, Rat.zero_add] using hcost⟩
    · have hpos : 0 < W := by grind
      let t : Rat := (n : Rat) / W
      have ht : 0 ≤ t := by
        apply Rat.not_lt.mp
        intro h
        exact (Rat.not_lt.mpr hn) (by simpa only [Rat.zero_mul] using (Rat.div_lt_iff hpos).mp h)
      have ht' : t ≤ 1 := by
        apply Rat.not_lt.mp
        intro h
        have hlt : W < (n : Rat) := by simpa only [Rat.one_mul] using (Rat.lt_div_iff hpos).mp h
        dsimp [W] at hlt
        grind
      have hfirst : W * t = n := by
        rw [Rat.mul_comm]
        exact Rat.div_mul_cancel hzero
      have hrest : W * (1 - t) = w := calc
        _ = W - W * t := by grind
        _ = w := by rw [hfirst]; dsimp [W]; grind
      have blendCoord (a b : Rat) :
          W * (t * a + (1 - t) * b) = (n : Rat) * a + w * b := calc
        _ = (W * t) * a + (W * (1 - t)) * b := by grind
        _ = _ := by rw [hfirst, hrest]
      refine ⟨ratBlend t (ratPoint p) q, ?_, ?_, ?_⟩
      · simp only [ratBlend, ratPoint, blendCoord, hx]
      · simp only [ratBlend, ratPoint, blendCoord, hy]
      · have h := Rat.mul_le_mul_of_nonneg_left (blend_le hφ (ratPoint p) q ht ht') hW
        rw [blendCoord, hE p] at h
        exact Rat.le_trans h (Rat.add_le_add_left.mpr hcost)

theorem convex_of_oneStrongConvex {φ : Rat × Rat → Rat} {E : Vec → Nat}
    (hφ : OneStrongConvex φ) (hE : ∀ p, φ (ratPoint p) = (E p : Rat)) :
    Convex E := by
  intro points p hx hy
  by_cases hw : weight points = 0
  · simp [hw]
  have hw' : (weight points : Rat) ≠ 0 := fun h => hw (Rat.natCast_eq_zero_iff.mp h)
  have hx' := congrArg (fun x : Int => (x : Rat)) hx
  have hy' := congrArg (fun x : Int => (x : Rat)) hy
  push_cast at hx' hy'
  obtain ⟨q, hqx, hqy, hcost⟩ := weighted_jensen hφ hE points
  rw [hx'] at hqx
  rw [hy'] at hqy
  have cancel {a b : Rat} (h : (weight points : Rat) * a = (weight points : Rat) * b) :
      a = b := by
    have he := congrArg (fun x : Rat => x / (weight points : Rat)) h
    simpa only [Rat.mul_comm (weight points : Rat), Rat.mul_div_cancel hw'] using he
  have hp : q = ratPoint p := Prod.ext (cancel hqx) (cancel hqy)
  rw [hp, hE p] at hcost
  exact Rat.natCast_le_natCast.mp (by simpa only [Rat.natCast_mul] using hcost)

private theorem square_cast (x : Int) : (GaussianMidpoint.square x : Rat) = (x : Rat)^2 := by
  have h := congrArg (fun i : Int => (i : Rat)) (Int.natAbs_mul_self (a := x))
  simpa only [GaussianMidpoint.square, Rat.intCast_mul, Rat.intCast_natCast, Rat.pow_succ,
    Rat.pow_zero, Rat.one_mul] using h

private theorem midpoint_cast (x y : Int) (h : x % 2 = y % 2) :
    (1/2 : Rat) * x + (1 - 1/2) * y = (((x + y) / 2 : Int) : Rat) := by
  have hsum : x + y = 2 * ((x + y) / 2) := by omega
  have hsum' := congrArg (fun i : Int => (i : Rat)) hsum
  push_cast at hsum'
  grind

private theorem halfDifference_le (x y : Int) (h : x % 2 = y % 2) :
    (((x - y) / 2).natAbs : Rat) ≤ (1/2 : Rat) * (1 - 1/2) * ((x : Rat) - y)^2 := by
  let d := (x - y) / 2
  change (d.natAbs : Rat) ≤ _
  have hdiff : x - y = 2 * d := by dsimp [d]; omega
  have hdiff' := congrArg (fun i : Int => (i : Rat)) hdiff
  push_cast at hdiff'
  calc
    _ ≤ (GaussianMidpoint.square d : Rat) := Rat.natCast_le_natCast.mpr (Nat.le_mul_self _)
    _ = _ := by rw [square_cast, hdiff']; grind

theorem parityStrongConvex_of_oneStrongConvex {φ : Rat × Rat → Rat} {E : Vec → Nat}
    (hφ : OneStrongConvex φ) (hE : ∀ p, φ (ratPoint p) = (E p : Rat)) :
    ParityStrongConvex E := by
  intro p q hx hy
  let mid : Vec := ((p.1 + q.1) / 2, (p.2 + q.2) / 2)
  have hmid : ratBlend (1/2) (ratPoint p) (ratPoint q) = ratPoint mid :=
    Prod.ext (midpoint_cast _ _ hx) (midpoint_cast _ _ hy)
  have h := hφ (ratPoint p) (ratPoint q) (1/2) (by grind) (by grind)
  rw [hmid, hE mid, hE p, hE q] at h
  have hdx := halfDifference_le p.1 q.1 hx
  have hdy := halfDifference_le p.2 q.2 hy
  apply Rat.natCast_le_natCast.mp
  simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat]
  change (2 : Rat) * (E mid : Rat) + 2 *
    ((((p.1 - q.1) / 2).natAbs : Rat) + (((p.2 - q.2) / 2).natAbs : Rat)) ≤ _
  simp only [ratSquaredDistance, ratPoint] at h
  grind

def OneStrongConvex1 (φ : Rat → Rat) : Prop :=
  ∀ x y t, 0 ≤ t → t ≤ 1 →
    φ (t*x + (1-t)*y) + t*(1-t)*(x-y)^2 ≤ t*φ x + (1-t)*φ y

theorem oneStrongConvex_square_extension {φ : Rat → Rat} (hφ : OneStrongConvex1 φ) :
    OneStrongConvex (fun p => φ p.1 + p.2^2) := by
  intro p q t ht ht'
  have h := hφ p.1 q.1 t ht ht'
  simp only [ratBlend, ratSquaredDistance]
  grind

private theorem square_extension_cast {φ : Rat → Rat} {E : Int → Nat}
    (hE : ∀ x : Int, φ x = (E x : Rat)) (p : Vec) :
    φ (ratPoint p).1 + (ratPoint p).2^2 = ((E p.1 + GaussianMidpoint.square p.2 : Nat) : Rat) := by
  simp only [ratPoint, hE, Rat.natCast_add, square_cast]

open ParityEnvelope in
theorem parityEnvelope_one_of_oneStrongConvex1 {φ : Rat → Rat} {E : Int → Nat}
    (hφ : OneStrongConvex1 φ) (hE : ∀ x : Int, φ x = (E x : Rat)) :
    StrongConvex 1 (fun p => E (coord p 0)) := by
  have hplane := parityStrongConvex_of_oneStrongConvex
    (oneStrongConvex_square_extension hφ) (square_extension_cast hE)
  intro p q hp hq hpq
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hp
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hq
  have h : (x % 2 == 1) = (y % 2 == 1) := by simpa [pointParity] using hpq
  have h' : x % 2 = 1 ↔ y % 2 = 1 := by
    simpa only [beq_iff_eq] using (show (x % 2 == 1) = true ↔ (y % 2 == 1) = true by rw [h])
  simpa [pointMidpoint, halfDifference, coord, GaussianMidpoint.square] using
    hplane (x, 0) (y, 0) (by omega) rfl

open ParityEnvelope in
theorem tropical_midpoint_rows_one_of_oneStrongConvex1 {φ : Rat → Rat} {E : Int → Nat}
    (hφ : OneStrongConvex1 φ) (hE : ∀ x : Int, φ x = (E x : Rat)) {m : Nat} (hm : 0 < m)
    {x y z : Int} (hz : x + y = 2 * z) {r s : Row}
    (hr : Fiber 1 m [x] r) (hs : Fiber 1 m [y] s) :
    ∃ a, Fiber 1 m [z] a ∧
      2 * rowEnergy (fun p => E (coord p 0)) a ≤
      rowEnergy (fun p => E (coord p 0)) r + rowEnergy (fun p => E (coord p 0)) s := by
  let E₂ : Vec → Nat := fun p => E p.1 + GaussianMidpoint.square p.2
  have hconvex : Convex E₂ :=
    convex_of_oneStrongConvex (oneStrongConvex_square_extension hφ) (square_extension_cast hE)
  let liftRow (r : Row) : List Vec := r.map fun p => (coord p 0, 0)
  have lift_fiber {x : Int} {r : Row} (hr : Fiber 1 m [x] r) :
      MeanFiber m (x, 0) (liftRow r) := by
    refine ⟨by simp [liftRow, hr.length_eq], ?_, ?_⟩
    · simpa [liftRow, sumX, rowCoord, List.map_map, Function.comp_def, coord] using hr.target 0
    · simp only [liftRow, sumY, List.map_map, Function.comp_def]
      change (r.map (Function.const _ (0 : Int))).sum = 0
      simp [List.map_const, List.sum_replicate_int]
  have lift_energy (r : Row) :
      totalEnergy E₂ (liftRow r) = rowEnergy (fun p => E (coord p 0)) r := by
    simp [E₂, liftRow, totalEnergy, rowEnergy, List.map_map, Function.comp_def, GaussianMidpoint.square]
  obtain ⟨a, ha, hcost⟩ :=
    tropical_midpoint_rows hconvex hm (h := (z, 0)) hz (by simp) (lift_fiber hr) (lift_fiber hs)
  let projectRow (a : List Vec) : Row := a.map fun p => [p.1]
  have hproj (a : List Vec) :
      rowEnergy (fun p => E (coord p 0)) (projectRow a) ≤ totalEnergy E₂ a := by
    induction a with
    | nil => simp [projectRow, rowEnergy, totalEnergy]
    | cons p a ih =>
      simp only [projectRow, rowEnergy, totalEnergy, List.map_cons, List.sum_cons] at ih ⊢
      change E p.1 + _ ≤ E p.1 + GaussianMidpoint.square p.2 + _
      omega
  refine ⟨projectRow a, ⟨by simp [projectRow, ha.1], ?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    rfl
  · intro i
    cases i with
    | zero => simpa [projectRow, rowCoord, coord, List.map_map, Function.comp_def, sumX] using ha.2.1
    | succ i =>
      simp only [projectRow, rowCoord, List.map_map, Function.comp_def]
      change (a.map (Function.const _ (0 : Int))).sum = 0
      simp [List.map_const, List.sum_replicate_int]
  · rw [lift_energy, lift_energy] at hcost
    exact Nat.le_trans (Nat.mul_le_mul_left 2 (hproj a)) hcost

open ParityEnvelope in
def OneDimensionalFiniteMass (m : Nat) (z : Int) (E : Int → Nat) (q : Rat) : Prop :=
  ∃ rows : List Row, rows.Nodup ∧ (∀ r ∈ rows, Fiber 1 m [z] r) ∧
    partialMass (fun p => E (coord p 0)) rows = q

open ParityEnvelope in
theorem oneDimensional_fiber {m : Nat} (hm : 0 < m) (x : Int) :
    Fiber 1 m [x] ([x] :: List.replicate (m - 1) [0]) := by
  refine ⟨by simp; omega, ?_, ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rfl
    · obtain rfl := List.eq_of_mem_replicate hp
      rfl
  · intro i
    cases i <;> simp [rowCoord, coord, List.map_replicate, List.sum_replicate_int]

open ParityEnvelope GaussianMidpoint Lean.Grind Std in
theorem oneDimensional_mass_midpoint_bound {R : Type} [CommRing R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] {ι : Rat → R} (e : MassEmbedding ι)
    {φ : Rat → Rat} {E : Int → Nat} (hφ : OneStrongConvex1 φ)
    (hE : ∀ x : Int, φ x = (E x : Rat)) {m : Nat} (hm : 0 < m)
    {x y z : Int} (hz : x + y = 2 * z) {L U Q : R}
    (hL : IsMassSup ι (OneDimensionalFiniteMass m x E) L)
    (hU : IsMassSup ι (OneDimensionalFiniteMass m y E) U)
    (hQ : IsMassSup ι (OneDimensionalFiniteMass m z E) Q) :
    L * U ≤ ι (((8 : Rat)^m)^2) * (Q * Q) := by
  let cost := rowEnergy (fun p => E (coord p 0))
  let C := (8 : Rat)^m
  have hs := parityEnvelope_one_of_oneStrongConvex1 hφ hE
  have upper {t a P} (hP : IsMassSup ι (OneDimensionalFiniteMass m t E) P)
      (hmin : ∀ r, ParityEnvelope.Fiber 1 m [t] r → cost a ≤ cost r) :
      P ≤ ι (C * dyadic (cost a)) := by
    apply hP.least
    rintro _ ⟨rows, hd, hf, rfl⟩
    exact e.le (by simpa only [Nat.one_mul] using finite_mass_bound hs hmin hd hf)
  obtain ⟨r, hr, hminr⟩ := minimum_exists (E := fun p => E (coord p 0))
    (oneDimensional_fiber hm x)
  obtain ⟨s, hs', hmins⟩ := minimum_exists (E := fun p => E (coord p 0))
    (oneDimensional_fiber hm y)
  obtain ⟨a, ha, hcost⟩ := tropical_midpoint_rows_one_of_oneStrongConvex1 hφ hE hm hz hr hs'
  have he : dyadic (cost r) * dyadic (cost s) ≤ dyadic (cost a) * dyadic (cost a) := by
    rw [← dyadic_add, ← dyadic_add]
    apply dyadic_antitone
    change 2 * cost a ≤ cost r + cost s at hcost
    omega
  have hC : 0 ≤ C := Rat.pow_nonneg (by grind)
  have nonneg {q : Rat} (hq : 0 ≤ q) : 0 ≤ ι q := by simpa only [e.zero] using e.le hq
  have hdₐ := nonneg (Rat.le_of_lt (dyadic_pos (cost a)))
  have hC₂ := nonneg (Rat.pow_nonneg (n := 2) hC)
  have hCr := nonneg (Rat.mul_nonneg hC (Rat.le_of_lt (dyadic_pos (cost r))))
  have hU₀ : 0 ≤ U := by simpa only [e.zero] using hU.upper 0 ⟨[], by simp, by simp, rfl⟩
  have hQₐ : ι (dyadic (cost a)) ≤ Q :=
    hQ.upper _ ⟨[a], by simp, by simpa using ha, by simp [partialMass, cost, Rat.add_zero]⟩
  have hEnd := le_trans (OrderedRing.mul_le_mul_of_nonneg_right (upper hL hminr) hU₀)
    (OrderedRing.mul_le_mul_of_nonneg_left (upper hU hmins) hCr)
  have hMid := le_trans (OrderedRing.mul_le_mul_of_nonneg_right hQₐ hdₐ)
    (OrderedRing.mul_le_mul_of_nonneg_left hQₐ (le_trans hdₐ hQₐ))
  have hRat := e.le (calc
    (C * dyadic (cost r)) * (C * dyadic (cost s)) =
        C^2 * (dyadic (cost r) * dyadic (cost s)) := by grind
    _ ≤ C^2 * (dyadic (cost a) * dyadic (cost a)) :=
      Rat.mul_le_mul_of_nonneg_left he (Rat.pow_nonneg hC))
  simp only [e.mul] at hEnd hRat
  exact le_trans hEnd (le_trans hRat (OrderedRing.mul_le_mul_of_nonneg_left hMid hC₂))

end ReeveTails.Planar
