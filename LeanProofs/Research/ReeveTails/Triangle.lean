import Std

namespace ReeveTails.Planar

abbrev Vec := Int × Int

def weight (points : List (Nat × Vec)) : Nat :=
  (points.map Prod.fst).sum

def weightedX (points : List (Nat × Vec)) : Int :=
  (points.map fun (n, p) => (n : Int) * p.1).sum

def weightedY (points : List (Nat × Vec)) : Int :=
  (points.map fun (n, p) => (n : Int) * p.2).sum

def weightedEnergy (E : Vec → Nat) (points : List (Nat × Vec)) : Nat :=
  (points.map fun (n, p) => n * E p).sum

def Convex (E : Vec → Nat) : Prop :=
  ∀ (points : List (Nat × Vec)) (p : Vec),
    weightedX points = (weight points : Int) * p.1 →
    weightedY points = (weight points : Int) * p.2 →
    weight points * E p ≤ weightedEnergy E points

private def mix (a b c x y z : Int) : Int := a*x + b*y + c*z

private structure Bary (u v w h : Vec) (m D a b c : Int) : Prop where
  pos : 0 < D
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  total : a + b + c = D
  x : m * mix a b c u.1 v.1 w.1 = D * h.1
  y : m * mix a b c u.2 v.2 w.2 = D * h.2

def InTriangle (u v w p : Vec) : Prop :=
  ∃ D a b c : Int, Bary u v w p 1 D a b c

private def det (u v w : Vec) : Int :=
  (v.1-u.1)*(w.2-u.2) - (v.2-u.2)*(w.1-u.1)

private theorem remainderDirection (x y z t d : Int)
    (hd : d = x*t-y*z) (hlarge : 1 < d) :
    ∃ e f : Int, (t*e-z*f) % d ≠ 0 ∨ (x*f-y*e) % d ≠ 0 := by
  by_cases h1 : t % d ≠ 0 ∨ (-y) % d ≠ 0
  · exact ⟨1, 0, by simpa using h1⟩
  by_cases h2 : (-z) % d ≠ 0 ∨ x % d ≠ 0
  · exact ⟨0, 1, by simpa using h2⟩
  have ht := Int.mul_ediv_cancel_of_emod_eq_zero (a := t) (b := d) (by omega)
  have hy := Int.mul_ediv_cancel_of_emod_eq_zero (a := -y) (b := d) (by omega)
  have hz := Int.mul_ediv_cancel_of_emod_eq_zero (a := -z) (b := d) (by omega)
  have hx := Int.mul_ediv_cancel_of_emod_eq_zero (a := x) (b := d) (by omega)
  let k := (x/d)*(t/d) - ((-y)/d)*((-z)/d)
  have hfactor : d * 1 = d * (d * k) := calc
    d * 1 = x*t-y*z := by simpa using hd
    _ = (d*(x/d))*(d*(t/d)) - (d*((-y)/d))*(d*((-z)/d)) := by
      rw [hx, ht, hy, hz]
      grind
    _ = d * (d * k) := by unfold k; grind
  have hone := Int.eq_of_mul_eq_mul_left (a := d) (by omega) hfactor
  have := Int.le_of_dvd (by decide : (0 : Int) < 1) ⟨k, hone⟩
  omega

private theorem parallelogramPoint (x y z t d : Int)
    (hd : d = x*t-y*z) (hlarge : 1 < d) :
    ∃ p q b c : Int, 0 ≤ b ∧ b < d ∧ 0 ≤ c ∧ c < d ∧
      (b ≠ 0 ∨ c ≠ 0) ∧ d*p = b*x+c*z ∧ d*q = b*y+c*t := by
  obtain ⟨e, f, hne⟩ := remainderDirection x y z t d hd hlarge
  let B := t*e-z*f
  let C := x*f-y*e
  let b := B % d
  let c := C % d
  have hb := Int.mul_ediv_add_emod B d
  have hc := Int.mul_ediv_add_emod C d
  have reduce (g i j : Int) (hg : d*g = B*i+C*j) :
      d*(g-(B/d)*i-(C/d)*j) = b*i+c*j := by
    calc
      _ = d*g-d*(B/d)*i-d*(C/d)*j := by grind
      _ = (B-d*(B/d))*i+(C-d*(C/d))*j := by rw [hg]; grind
      _ = _ := by
        have hb' : B-d*(B/d) = b := by change _ = B % d; omega
        have hc' : C-d*(C/d) = c := by change _ = C % d; omega
        rw [hb', hc']
  refine ⟨e-(B/d)*x-(C/d)*z, f-(B/d)*y-(C/d)*t, b, c,
    Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega),
    Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega), hne,
    reduce e x z ?_, reduce f y t ?_⟩
  all_goals rw [hd]; simp only [B, C]; grind

-- Reduce a unit coordinate vector modulo the two edge vectors, then reflect
-- the result across their sum if it lies beyond the opposite edge.
private theorem trianglePoint (u v w : Vec) (d : Int)
    (hd : d = det u v w) (hlarge : 1 < d) :
    ∃ (p : Vec) (a b c : Int), Bary u v w p 1 d a b c ∧ a < d ∧ b < d ∧ c < d := by
  obtain ⟨p, q, b, c, hb, hbd, hc, hcd, hne, hx, hy⟩ :=
    parallelogramPoint (v.1-u.1) (v.2-u.2) (w.1-u.1) (w.2-u.2) d hd hlarge
  by_cases hsum : b+c ≤ d
  · refine ⟨(u.1+p,u.2+q), d-b-c, b, c, ⟨by omega, by omega, hb, hc, by omega, ?_, ?_⟩,
      by omega, hbd, hcd⟩
    · simp only [Int.one_mul, mix]
      calc
        _ = d*u.1+(b*(v.1-u.1)+c*(w.1-u.1)) := by grind
        _ = _ := by rw [← hx]; grind
    · simp only [Int.one_mul, mix]
      calc
        _ = d*u.2+(b*(v.2-u.2)+c*(w.2-u.2)) := by grind
        _ = _ := by rw [← hy]; grind
  · refine ⟨(v.1+w.1-u.1-p,v.2+w.2-u.2-q), b+c-d, d-b, d-c,
      ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩,
      by omega, by omega, by omega⟩
    · simp only [Int.one_mul, mix]
      calc
        _ = d*(v.1+w.1-u.1)-(b*(v.1-u.1)+c*(w.1-u.1)) := by grind
        _ = _ := by rw [← hx]; grind
    · simp only [Int.one_mul, mix]
      calc
        _ = d*(v.2+w.2-u.2)-(b*(v.2-u.2)+c*(w.2-u.2)) := by grind
        _ = _ := by rw [← hy]; grind

private theorem Bary.cycle {u v w h : Vec} {m D a b c : Int}
    (H : Bary u v w h m D a b c) : Bary v w u h m D b c a := by
  refine ⟨H.pos, H.hb, H.hc, H.ha, ?_, ?_, ?_⟩
  · have := H.total
    omega
  · simpa [mix, Int.add_assoc, Int.add_comm, Int.add_left_comm] using H.x
  · simpa [mix, Int.add_assoc, Int.add_comm, Int.add_left_comm] using H.y

private theorem Bary.swap {u v w h : Vec} {m D a b c : Int}
    (H : Bary u v w h m D a b c) : Bary u w v h m D a c b := by
  refine ⟨H.pos, H.ha, H.hc, H.hb, ?_, ?_, ?_⟩
  · have := H.total
    omega
  · simpa [mix, Int.add_assoc, Int.add_comm, Int.add_left_comm] using H.x
  · simpa [mix, Int.add_assoc, Int.add_comm, Int.add_left_comm] using H.y

private theorem det_cycle (u v w : Vec) : det v w u = det u v w := by
  unfold det
  grind

private theorem det_swap (u v w : Vec) : det u w v = -det u v w := by
  unfold det
  grind

private theorem inside_left (u v w : Vec) : InTriangle u v w u :=
  ⟨1, 1, 0, 0, ⟨by decide, by decide, by decide, by decide, rfl,
    by simp [mix], by simp [mix]⟩⟩

private theorem inside_cycle {u v w p : Vec} (H : InTriangle u v w p) :
    InTriangle v w u p := by
  obtain ⟨D, a, b, c, h⟩ := H
  exact ⟨D, b, c, a, h.cycle⟩

private theorem inside_swap {u v w p : Vec} (H : InTriangle u v w p) :
    InTriangle u w v p := by
  obtain ⟨D, a, b, c, h⟩ := H
  exact ⟨D, a, c, b, h.swap⟩

private def Refined (E : Vec → Nat) (u v w h : Vec) (m : Nat) (D a b c : Int) : Prop :=
  ∃ points : List (Nat × Vec), weight points = m ∧
    weightedX points = h.1 ∧ weightedY points = h.2 ∧
    D * (weightedEnergy E points : Int) ≤ (m : Int) * mix a b c (E u) (E v) (E w) ∧
    ∀ n p, (n,p) ∈ points → InTriangle u v w p

private theorem Refined.uncycle {E : Vec → Nat} {u v w h : Vec} {m : Nat} {D a b c : Int}
    (H : Refined E v w u h m D b c a) : Refined E u v w h m D a b c := by
  obtain ⟨points, hn, hx, hy, hE, hi⟩ := H
  refine ⟨points, hn, hx, hy, ?_, fun n p hp => inside_cycle (inside_cycle (hi n p hp))⟩
  simpa [mix, Int.add_assoc, Int.add_comm, Int.add_left_comm] using hE

private theorem Refined.unswap {E : Vec → Nat} {u v w h : Vec} {m : Nat} {D a b c : Int}
    (H : Refined E u w v h m D a c b) : Refined E u v w h m D a b c := by
  obtain ⟨points, hn, hx, hy, hE, hi⟩ := H
  refine ⟨points, hn, hx, hy, ?_, fun n p hp => inside_swap (hi n p hp)⟩
  simpa [mix, Int.add_assoc, Int.add_comm, Int.add_left_comm] using hE

private theorem jensen {E : Vec → Nat} (hE : Convex E) {u v w p : Vec} {d r s t : Int}
    (H : Bary u v w p 1 d r s t) : d * (E p : Int) ≤ mix r s t (E u) (E v) (E w) := by
  let points : List (Nat × Vec) := [(r.toNat,u), (s.toNat,v), (t.toNat,w)]
  have hD : (weight points : Int) = d := by
    simpa [points, weight, Int.add_assoc, Int.toNat_of_nonneg H.ha, Int.toNat_of_nonneg H.hb,
      Int.toNat_of_nonneg H.hc] using H.total
  have hx : weightedX points = (weight points : Int) * p.1 := by
    rw [hD]
    simpa [points, weightedX, mix, Int.add_assoc, Int.toNat_of_nonneg H.ha,
      Int.toNat_of_nonneg H.hb, Int.toNat_of_nonneg H.hc] using H.x
  have hy : weightedY points = (weight points : Int) * p.2 := by
    rw [hD]
    simpa [points, weightedY, mix, Int.add_assoc, Int.toNat_of_nonneg H.ha,
      Int.toNat_of_nonneg H.hb, Int.toNat_of_nonneg H.hc] using H.y
  have hh := Int.ofNat_le.mpr (hE points p hx hy)
  rw [Int.natCast_mul, hD] at hh
  simpa [points, weightedEnergy, mix, Int.add_assoc, Int.toNat_of_nonneg H.ha,
    Int.toNat_of_nonneg H.hb, Int.toNat_of_nonneg H.hc] using hh

private theorem scaledMix {D m a b c i j k x y z H : Int} (hD : 0 < D)
    (hi : D*i = m*a) (hj : D*j = m*b) (hk : D*k = m*c)
    (h : m * mix a b c x y z = D*H) : mix i j k x y z = H := by
  apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hD)
  calc
    D * mix i j k x y z = (D*i)*x+(D*j)*y+(D*k)*z := by unfold mix; grind
    _ = m * mix a b c x y z := by rw [hi, hj, hk]; unfold mix; grind
    _ = D*H := h

private theorem unimodular {E : Vec → Nat} {u v w h : Vec} {m : Nat} {D a b c : Int}
    (H : Bary u v w h m D a b c) (hdet : det u v w = 1) :
    Refined E u v w h m D a b c := by
  let j := (h.1-(m : Int)*u.1)*(w.2-u.2) - (h.2-(m : Int)*u.2)*(w.1-u.1)
  let k := (v.1-u.1)*(h.2-(m : Int)*u.2) - (v.2-u.2)*(h.1-(m : Int)*u.1)
  let i := (m : Int)-j-k
  have shift (x y z q : Int) (hx : (m : Int) * mix a b c x y z = D*q) :
      D*(q-(m : Int)*x) = (m : Int)*(b*(y-x)+c*(z-x)) := by
    calc
      _ = D*q-(m : Int)*((a+b+c)*x) := by rw [H.total]; grind
      _ = _ := by rw [← hx]; unfold mix; grind
  have hx := shift _ _ _ _ H.x
  have hy := shift _ _ _ _ H.y
  have hj : D*j = (m : Int)*b := calc
    _ = (D*(h.1-(m : Int)*u.1))*(w.2-u.2) - (D*(h.2-(m : Int)*u.2))*(w.1-u.1) := by
      unfold j
      grind
    _ = (m : Int)*b*det u v w := by rw [hx, hy]; unfold det; grind
    _ = _ := by simp [hdet]
  have hk : D*k = (m : Int)*c := calc
    _ = (v.1-u.1)*(D*(h.2-(m : Int)*u.2)) - (v.2-u.2)*(D*(h.1-(m : Int)*u.1)) := by
      unfold k
      grind
    _ = (m : Int)*c*det u v w := by rw [hx, hy]; unfold det; grind
    _ = _ := by simp [hdet]
  have hi : D*i = (m : Int)*a := calc
    _ = (a+b+c)*(m : Int)-D*j-D*k := by rw [H.total]; unfold i; grind
    _ = _ := by rw [hj, hk]; grind
  have hm : 0 ≤ (m : Int) := Int.natCast_nonneg m
  have ni : 0 ≤ i := (Int.mul_le_mul_left H.pos).mp (by simpa [hi] using Int.mul_nonneg hm H.ha)
  have nj : 0 ≤ j := (Int.mul_le_mul_left H.pos).mp (by simpa [hj] using Int.mul_nonneg hm H.hb)
  have nk : 0 ≤ k := (Int.mul_le_mul_left H.pos).mp (by simpa [hk] using Int.mul_nonneg hm H.hc)
  have hsum : i+j+k = (m : Int) := by unfold i; omega
  refine ⟨[(i.toNat,u), (j.toNat,v), (k.toNat,w)], ?_, ?_, ?_, ?_, ?_⟩
  · apply Int.ofNat_inj.mp
    simpa [weight, Int.toNat_of_nonneg ni, Int.toNat_of_nonneg nj, Int.toNat_of_nonneg nk,
      Int.add_assoc] using hsum
  · simpa [weightedX, mix, Int.toNat_of_nonneg ni, Int.toNat_of_nonneg nj,
      Int.toNat_of_nonneg nk, Int.add_assoc] using scaledMix H.pos hi hj hk H.x
  · simpa [weightedY, mix, Int.toNat_of_nonneg ni, Int.toNat_of_nonneg nj,
      Int.toNat_of_nonneg nk, Int.add_assoc] using scaledMix H.pos hi hj hk H.y
  · have he : D * mix i j k (E u) (E v) (E w) = (m : Int) * mix a b c (E u) (E v) (E w) := calc
      _ = (D*i)*(E u : Int)+(D*j)*(E v : Int)+(D*k)*(E w : Int) := by unfold mix; grind
      _ = _ := by rw [hi, hj, hk]; unfold mix; grind
    apply Int.le_of_eq
    simpa [weightedEnergy, mix, Int.toNat_of_nonneg ni,
      Int.toNat_of_nonneg nj, Int.toNat_of_nonneg nk, Int.add_assoc] using he
  · intro n p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
    rcases hp with hp | hp | hp
    · rw [hp.2]
      exact inside_left u v w
    · rw [hp.2]
      exact inside_cycle (inside_cycle (inside_left v w u))
    · rw [hp.2]
      exact inside_cycle (inside_left w u v)

private theorem minRatio (a b c r s t : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) (hp : 0 < r+s+t) :
    (0 < r ∧ a*s ≤ b*r ∧ a*t ≤ c*r) ∨
    (0 < s ∧ b*t ≤ c*s ∧ b*r ≤ a*s) ∨
    (0 < t ∧ c*r ≤ a*t ∧ c*s ≤ b*t) := by
  have trans (x y z i j k : Int) (hj : 0 < j) (hk : 0 ≤ k) (hi : 0 ≤ i)
      (hxy : x*j ≤ y*i) (hyz : y*k ≤ z*j) : x*k ≤ z*i := by
    have h1 := Int.mul_le_mul_of_nonneg_right hxy hk
    have h2 := Int.mul_le_mul_of_nonneg_right hyz hi
    apply Int.le_of_mul_le_mul_right _ hj
    grind
  have pos (x y i j : Int) (hi : 0 ≤ i) (hj : 0 ≤ j) (hy : 0 ≤ y)
      (h : ¬ x*j ≤ y*i) : 0 < j := by
    by_cases hj0 : j = 0
    · subst j
      exact False.elim (h (by simpa using Int.mul_nonneg hy hi))
    · omega
  have merge (x y z i j k : Int) (hz : 0 ≤ z) (hi : 0 < i) (hj : 0 ≤ j)
      (hk : 0 ≤ k) (hxy : x*j ≤ y*i) :
      (x*k ≤ z*i) ∨ (0 < k ∧ z*i ≤ x*k ∧ z*j ≤ y*k) := by
    by_cases hxz : x*k ≤ z*i
    · exact Or.inl hxz
    · have hzx : z*i ≤ x*k := by omega
      exact Or.inr ⟨pos x z i k (Int.le_of_lt hi) hk hz hxz, hzx,
        trans z x y k i j hi hj hk hzx hxy⟩
  by_cases hra : 0 < r
  · by_cases hab : a*s ≤ b*r
    · obtain h | h := merge a b c r s t hc hra hs ht hab
      · exact Or.inl ⟨hra, hab, h⟩
      · exact Or.inr (Or.inr h)
    · have hsb := pos a b r s hr hs hb hab
      have hba : b*r ≤ a*s := by omega
      obtain h | h := merge b a c s r t hc hsb hr ht hba
      · exact Or.inr (Or.inl ⟨hsb, h, hba⟩)
      · exact Or.inr (Or.inr ⟨h.1, h.2.2, h.2.1⟩)
  · have hr0 : r = 0 := by omega
    subst r
    by_cases hsb : 0 < s
    · by_cases hbc : b*t ≤ c*s
      · exact Or.inr (Or.inl ⟨hsb, hbc, by simp [Int.mul_nonneg ha hs]⟩)
      · exact Or.inr (Or.inr ⟨pos b c s t hs ht hc hbc,
          by simp [Int.mul_nonneg ha ht], by omega⟩)
    · have hs0 : s = 0 := by omega
      subst s
      exact Or.inr (Or.inr ⟨by omega, by simp [Int.mul_nonneg ha ht],
        by simp [Int.mul_nonneg hb ht]⟩)


private theorem replaceCoord
    (a b c r s t d D m p u v w h : Int)
    (hp : d*p = r*u + s*v + t*w)
    (hz : m*(a*u+b*v+c*w) = D*h) :
    m*((a*d)*p+(b*r-a*s)*v+(c*r-a*t)*w)=D*r*h := by
  calc
    _ = m*(a*(d*p)+(b*r-a*s)*v+(c*r-a*t)*w) := by grind
    _ = r*(m*(a*u+b*v+c*w)) := by rw [hp]; grind
    _ = _ := by rw [hz]; grind

private theorem replaceCost
    (a b c r s t d p u v w : Int)
    (ha : 0 ≤ a) (hp : d*p ≤ r*u + s*v + t*w) :
    (a*d)*p+(b*r-a*s)*v+(c*r-a*t)*w ≤ r*(a*u+b*v+c*w) := by
  have h := Int.mul_le_mul_of_nonneg_left hp ha
  grind

private theorem replaceSum
    (a b c r s t d D : Int)
    (hp : r+s+t=d) (hz : a+b+c=D) :
    a*d+(b*r-a*s)+(c*r-a*t)=D*r := by
  calc
    _ = a*(d-(r+s+t))+(a+b+c)*r := by grind
    _ = _ := by rw [hp, hz]; grind

private theorem detReplace
    (p u v w : Vec) (d r s t : Int)
    (hd : 0 < d) (hdet : det u v w = d) (hsum : r+s+t=d)
    (hx : d*p.1=r*u.1+s*v.1+t*w.1)
    (hy : d*p.2=r*u.2+s*v.2+t*w.2) :
    det p v w = r := by
  apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hd)
  calc
    _ = (w.1-v.1)*(d*(p.2-v.2))-(w.2-v.2)*(d*(p.1-v.1)) := by
      unfold det
      grind
    _ = (w.1-v.1)*(r*(u.2-v.2)+t*(w.2-v.2))-
        (w.2-v.2)*(r*(u.1-v.1)+t*(w.1-v.1)) := by
      have aux (P U V W : Int) (H : d*P = r*U+s*V+t*W) :
          d*(P-V)=r*(U-V)+t*(W-V) := by
        calc
          _ = d*P - (r+s+t)*V := by rw [hsum]; grind
          _ = _ := by rw [H]; grind
      rw [aux _ _ _ _ hx, aux _ _ _ _ hy]
    _ = r * det u v w := by
      unfold det
      grind
    _ = _ := by rw [hdet]; grind


private theorem det_cyclic (u v w : Vec) : det u v w = det v w u := by
  unfold det
  grind

private theorem insideReplace {u v w p z : Vec} {d r s t : Int}
    (hp : Bary u v w p 1 d r s t) (hz : InTriangle p v w z) :
    InTriangle u v w z := by
  obtain ⟨D, a, b, c, hz⟩ := hz
  have coord (Z P U V W : Int)
      (hP : mix r s t U V W = d*P) (hZ : mix a b c P V W = D*Z) :
      1*mix (a*r) (a*s+b*d) (a*t+c*d) U V W = (D*d)*Z := by
    calc
      _ = a*(mix r s t U V W)+b*d*V+c*d*W := by unfold mix; grind
      _ = d*(mix a b c P V W) := by rw [hP]; unfold mix; grind
      _ = _ := by rw [hZ]; grind
  refine ⟨D*d, a*r, a*s+b*d, a*t+c*d,
    ⟨Int.mul_pos hz.pos hp.pos, Int.mul_nonneg hz.ha hp.ha, ?_, ?_, ?_,
      coord _ _ _ _ _ (by simpa using hp.x) (by simpa using hz.x),
      coord _ _ _ _ _ (by simpa using hp.y) (by simpa using hz.y)⟩⟩
  · exact Int.add_nonneg (Int.mul_nonneg hz.ha hp.hb)
      (Int.mul_nonneg hz.hb (Int.le_of_lt hp.pos))
  · exact Int.add_nonneg (Int.mul_nonneg hz.ha hp.hc)
      (Int.mul_nonneg hz.hc (Int.le_of_lt hp.pos))
  · calc
      _ = a*(r+s+t)+(b+c)*d := by grind
      _ = (a+b+c)*d := by rw [hp.total]; grind
      _ = _ := by rw [hz.total]

private theorem Bary.replace {u v w p h : Vec} {m D a b c d r s t : Int}
    (H : Bary u v w h m D a b c) (P : Bary u v w p 1 d r s t)
    (hr : 0 < r) (hs : a*s ≤ b*r) (ht : a*t ≤ c*r) :
    Bary p v w h m (D*r) (a*d) (b*r-a*s) (c*r-a*t) := by
  refine ⟨Int.mul_pos H.pos hr, Int.mul_nonneg H.ha (Int.le_of_lt P.pos),
    by omega, by omega, replaceSum _ _ _ _ _ _ _ _ P.total H.total, ?_, ?_⟩
  · exact replaceCoord _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by simpa [mix] using P.x.symm) H.x
  · exact replaceCoord _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by simpa [mix] using P.y.symm) H.y

private theorem Refined.unreplace {E : Vec → Nat} (hE : Convex E)
    {u v w p h : Vec} {m : Nat} {D a b c d r s t : Int}
    (H : Bary u v w h m D a b c) (P : Bary u v w p 1 d r s t) (hr : 0 < r)
    (R : Refined E p v w h m (D*r) (a*d) (b*r-a*s) (c*r-a*t)) :
    Refined E u v w h m D a b c := by
  obtain ⟨points, hn, hx, hy, hcost, hi⟩ := R
  refine ⟨points, hn, hx, hy, ?_, fun n q hq => insideReplace P (hi n q hq)⟩
  have hj := jensen hE P
  have hreplace :
      mix (a*d) (b*r-a*s) (c*r-a*t) (E p) (E v) (E w) ≤
        r * mix a b c (E u) (E v) (E w) :=
    replaceCost _ _ _ _ _ _ _ _ _ _ _ H.ha hj
  apply (Int.mul_le_mul_left hr).mp
  calc
    _ = (D*r) * (weightedEnergy E points : Int) := by grind
    _ ≤ (m : Int) * mix (a*d) (b*r-a*s) (c*r-a*t) (E p) (E v) (E w) := hcost
    _ ≤ (m : Int) * (r * mix a b c (E u) (E v) (E w)) :=
      Int.mul_le_mul_of_nonneg_left hreplace (Int.natCast_nonneg m)
    _ = _ := by grind

private theorem refinePositive (E : Vec → Nat) (hE : Convex E) (h : Vec) (m : Nat)
    (D : Int) (n : Nat) :
    ∀ (u v w : Vec) (a b c : Int), det u v w = (n : Int) → 0 < n →
      Bary u v w h m D a b c → Refined E u v w h m D a b c := by
  induction n using Nat.strongRecOn generalizing D with
  | ind n ih =>
    intro u v w a b c hdet hn H
    by_cases hone : n = 1
    · exact unimodular H (by simpa [hone] using hdet)
    have hlarge : 1 < (n : Int) := by omega
    obtain ⟨p, r, s, t, P, hrd, hsd, htd⟩ := trianglePoint u v w n hdet.symm hlarge
    have descend {U V W : Vec} {A B C R S T : Int}
        (hdet' : det U V W = (n : Int)) (H' : Bary U V W h m D A B C)
        (P' : Bary U V W p 1 n R S T) (hR : 0 < R) (hRn : R < (n : Int))
        (hS : A*S ≤ B*R) (hT : A*T ≤ C*R) : Refined E U V W h m D A B C := by
      have hchild := detReplace p U V W n R S T (by omega) hdet' P'.total
        (by simpa [mix] using P'.x.symm) (by simpa [mix] using P'.y.symm)
      have hRn' : R.toNat < n := by omega
      apply Refined.unreplace hE H' P' hR
      exact ih R.toNat hRn' (D*R) p V W _ _ _
        (by rwa [Int.toNat_of_nonneg (Int.le_of_lt hR)]) (by omega) (H'.replace P' hR hS hT)
    have hsum : 0 < r+s+t := by rw [P.total]; omega
    rcases minRatio a b c r s t H.ha H.hb H.hc P.ha P.hb P.hc hsum with
      ⟨hr, hs, ht⟩ | ⟨hs, ht, hr⟩ | ⟨ht, hr, hs⟩
    · exact descend hdet H P hr hrd hs ht
    · exact Refined.uncycle (descend (by rwa [det_cycle]) H.cycle P.cycle hs hsd ht hr)
    · exact Refined.uncycle (Refined.uncycle
        (descend (by rwa [det_cycle, det_cycle]) H.cycle.cycle P.cycle.cycle ht htd hr hs))

private theorem refinePoint {E : Vec → Nat} {u v w h : Vec} {m : Nat} {D a b c : Int}
    (hx : (m : Int)*u.1 = h.1) (hy : (m : Int)*u.2 = h.2)
    (he : D*(E u : Int) = mix a b c (E u) (E v) (E w)) : Refined E u v w h m D a b c := by
  refine ⟨[(m,u)], by simp [weight], by simpa [weightedX] using hx,
    by simpa [weightedY] using hy, ?_, ?_⟩
  · simp [weightedEnergy, ← he]
    grind
  · intro n p hp
    simp at hp
    rw [hp.2]
    exact inside_left u v w

private theorem primitiveEdge (x y : Int) (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ g i j : Int, 0 < g ∧ Int.gcd i j = 1 ∧ x=g*i ∧ y=g*j := by
  let g := Int.gcd x y
  have hg : 0 < g := Int.gcd_pos_iff.mpr h
  refine ⟨g, x/(g : Int), y/(g : Int), by omega, Int.gcd_ediv_gcd_ediv_gcd hg, ?_, ?_⟩
  · exact (Int.mul_ediv_cancel' (Int.gcd_dvd_left x y)).symm
  · exact (Int.mul_ediv_cancel' (Int.gcd_dvd_right x y)).symm

-- Divide the total index k among m adjacent indices. At the right endpoint the
-- remainder is zero, so the otherwise unused index is clamped to the endpoint.
private theorem splitIndex {m g k : Int} (hm : 0 < m) (hg : 0 < g)
    (hk : 0 ≤ k) (hkg : k ≤ m*g) :
    ∃ l r j j' : Int, 0 ≤ l ∧ 0 ≤ r ∧ 0 ≤ j ∧ j ≤ g ∧
      0 ≤ j' ∧ j' ≤ g ∧ l+r=m ∧ l*j+r*j'=k := by
  let j := k/m
  let r := k%m
  let j' := min (j+1) g
  have hj0 : 0 ≤ j := Int.ediv_nonneg hk (Int.le_of_lt hm)
  have hjg : j ≤ g := Int.ediv_le_of_le_mul hm (by simpa [Int.mul_comm] using hkg)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (Int.ne_of_gt hm)
  have hrm : r < m := Int.emod_lt_of_pos _ hm
  have hdiv : m*j+r=k := Int.mul_ediv_add_emod k m
  refine ⟨m-r, r, j, j', by omega, hr0, hj0, hjg,
    Int.le_min.mpr ⟨by omega, by omega⟩, Int.min_le_right _ _, by omega, ?_⟩
  by_cases hj : j < g
  · have hnext : j' = j+1 := Int.min_eq_left (by omega)
    rw [hnext, ← hdiv]
    grind
  · have hj' : j = g := by omega
    have hrz : r = 0 := by rw [hj'] at hdiv; omega
    rw [hrz]
    simpa [hrz] using hdiv

private theorem segmentRefine {E : Vec → Nat} (hE : Convex E)
    {u v w h : Vec} {m : Nat} {D a b : Int} (hm : 0 < m)
    (H : Bary u v w h m D a b 0) : Refined E u v w h m D a b 0 := by
  have hsum : a+b=D := by have := H.total; omega
  by_cases huv : u = v
  · subst v
    have same (x y q : Int) (hx : (m : Int)*mix a b 0 x x q = D*y) :
        (m : Int)*x = y := by
      apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt H.pos)
      calc
        _ = (m : Int)*((a+b)*x) := by rw [hsum]; grobner
        _ = _ := by unfold mix at hx; grobner
    apply refinePoint (same _ _ _ H.x) (same _ _ _ H.y)
    unfold mix
    grobner
  have hneq : v.1-u.1 ≠ 0 ∨ v.2-u.2 ≠ 0 := by
    by_cases hx : v.1-u.1 = 0
    · right
      intro hy
      exact huv (Prod.ext (by omega) (by omega))
    · exact Or.inl hx
  obtain ⟨g, dx, dy, hg, hprim, hdx, hdy⟩ := primitiveEdge _ _ hneq
  let n := (m : Int)*b*g
  have hn : 0 ≤ n := Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg m) H.hb)
    (Int.le_of_lt hg)
  have moment (U V W S t : Int) (he : V-U=g*t) (hs : (m : Int)*mix a b 0 U V W=D*S) :
      D*(S-(m : Int)*U)=n*t := by
    calc
      _ = D*S-(m : Int)*(a+b)*U := by rw [hsum]; grobner
      _ = (m : Int)*b*(V-U) := by rw [← hs]; unfold mix; grobner
      _ = _ := by rw [he]; unfold n; grobner
  have hx := moment _ _ _ _ _ hdx H.x
  have hy := moment _ _ _ _ _ hdy H.y
  have hdvd : D ∣ n := by
    have hd := Int.dvd_coe_gcd ⟨_, hx.symm⟩ ⟨_, hy.symm⟩
    simpa [Int.gcd_mul_left, hprim, Int.natAbs_of_nonneg hn] using hd
  let k := n/D
  have hk : D*k=n := Int.mul_ediv_cancel' hdvd
  have hkg : k ≤ (m : Int)*g := by
    apply (Int.mul_le_mul_left H.pos).mp
    rw [hk]
    have hbD : b ≤ D := by have := H.ha; omega
    have hbound := Int.mul_le_mul_of_nonneg_right hbD
      (Int.mul_nonneg (Int.natCast_nonneg m) (Int.le_of_lt hg))
    simpa only [n, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using hbound
  obtain ⟨l, r, j, j', hl, hr, hj0, hjg, hj'0, hj'g, hlr, hindex⟩ :=
    splitIndex (by omega : 0 < (m : Int)) hg
      (Int.ediv_nonneg hn (Int.le_of_lt H.pos)) hkg
  let p (i : Int) : Vec := (u.1+i*dx, u.2+i*dy)
  have hP (i : Int) (hi0 : 0 ≤ i) (hig : i ≤ g) :
      Bary u v w (p i) 1 g (g-i) i 0 := by
    have coord (U V W t : Int) (he : V-U=g*t) :
        mix (g-i) i 0 U V W = g*(U+i*t) := by
      have he' : V = U+g*t := by omega
      rw [he']
      unfold mix
      grobner
    exact ⟨hg, by omega, hi0, by omega, by omega,
      by simpa [p] using coord _ _ _ _ hdx, by simpa [p] using coord _ _ _ _ hdy⟩
  have coord (U t S : Int) (hs : D*(S-(m : Int)*U)=n*t) :
      l*(U+j*t)+r*(U+j'*t)=S := by
    calc
      _ = (l+r)*U+(l*j+r*j')*t := by grobner
      _ = S := by
        rw [hlr, hindex]
        apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt H.pos)
        calc
          _ = D*((m : Int)*U)+(D*k)*t := by grobner
          _ = _ := by rw [hk, ← hs]; grobner
  refine ⟨[(l.toNat,p j),(r.toNat,p j')], ?_, ?_, ?_, ?_, ?_⟩
  · apply Int.ofNat_inj.mp
    simpa [weight, Int.toNat_of_nonneg hl, Int.toNat_of_nonneg hr] using hlr
  · simpa [weightedX, p, Int.toNat_of_nonneg hl, Int.toNat_of_nonneg hr] using coord _ _ _ hx
  · simpa [weightedY, p, Int.toNat_of_nonneg hl, Int.toNat_of_nonneg hr] using coord _ _ _ hy
  · simp only [weightedEnergy, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, Int.natCast_add, Int.natCast_mul, Int.toNat_of_nonneg hl, Int.toNat_of_nonneg hr]
    apply (Int.mul_le_mul_left hg).mp
    have hp := jensen hE (hP j hj0 hjg)
    have hq := jensen hE (hP j' hj'0 hj'g)
    have hle := Int.mul_le_mul_of_nonneg_left
      (Int.add_le_add (Int.mul_le_mul_of_nonneg_left hp hl) (Int.mul_le_mul_of_nonneg_left hq hr))
      (Int.le_of_lt H.pos)
    have hleft : D*((m : Int)*g-k) = (m : Int)*a*g := by
      rw [Int.mul_sub, hk, ← hsum]
      unfold n
      grobner
    calc
      _ = D * (l*(g*(E (p j) : Int)) + r*(g*(E (p j') : Int))) := by grobner
      _ ≤ D * (l*mix (g-j) j 0 (E u) (E v) (E w) +
          r*mix (g-j') j' 0 (E u) (E v) (E w)) := hle
      _ = D * (((m : Int)*g-k)*(E u : Int) + k*(E v : Int)) := by
        calc
          _ = D*(((l+r)*g-(l*j+r*j'))*(E u : Int)+(l*j+r*j')*(E v : Int)) := by
            unfold mix
            grobner
          _ = _ := by rw [hlr, hindex]
      _ = (D*((m : Int)*g-k))*(E u : Int)+(D*k)*(E v : Int) := by grobner
      _ = _ := by rw [hleft, hk]; unfold n mix; grobner
  · intro count z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hz
    rcases hz with hz | hz
    · rw [hz.2]
      exact ⟨g, g-j, j, 0, hP j hj0 hjg⟩
    · rw [hz.2]
      exact ⟨g, g-j', j', 0, hP j' hj'0 hj'g⟩

private theorem mergeDuplicate {E : Vec → Nat} (hE : Convex E)
    {u v h : Vec} {m : Nat} {D a b c : Int} (hm : 0 < m)
    (H : Bary u v u h m D a b c) : Refined E u v u h m D a b c := by
  have merge (x y : Int) : mix (a+c) b 0 x y x = mix a b c x y x := by
    unfold mix
    grobner
  have H' : Bary u v u h m D (a+c) b 0 :=
    ⟨H.pos, Int.add_nonneg H.ha H.hc, H.hb, by omega, by have := H.total; omega,
      by rw [merge]; exact H.x, by rw [merge]; exact H.y⟩
  obtain ⟨points, hn, hx, hy, he, hi⟩ := segmentRefine hE hm H'
  rw [merge] at he
  exact ⟨points, hn, hx, hy, he, hi⟩

private theorem refineWithMiddle {E : Vec → Nat} (hE : Convex E)
    {u v w h : Vec} {m : Nat} {D a b c d r s : Int} (hm : 0 < m)
    (H : Bary u v w h m D a b c) (P : Bary u v w w 1 d r s 0) :
    Refined E u v w h m D a b c := by
  have hsum : 0 < r+s+0 := by rw [P.total]; exact P.pos
  rcases minRatio a b c r s 0 H.ha H.hb H.hc P.ha P.hb P.hc hsum with
    ⟨hr, hs, ht⟩ | ⟨hs, ht, hr⟩ | ⟨ht, _, _⟩
  · apply Refined.unreplace hE H P hr
    exact mergeDuplicate hE hm (H.replace P hr hs ht)
  · apply Refined.uncycle
    apply Refined.unreplace hE H.cycle P.cycle hs
    exact Refined.unswap (mergeDuplicate hE hm ((H.cycle.replace P.cycle hs ht hr).swap))
  · omega

private theorem betweenX (u v w : Vec) (hu : u.1 ≤ w.1) (hv : w.1 ≤ v.1)
    (hwidth : u.1 < v.1) (hdet : det u v w = 0) :
    ∃ d r s : Int, Bary u v w w 1 d r s 0 := by
  refine ⟨v.1-u.1, v.1-w.1, w.1-u.1, ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩⟩
  · simp only [mix, Int.one_mul, Int.zero_mul, Int.add_zero]
    grobner
  · simp only [mix, Int.one_mul, Int.zero_mul, Int.add_zero]
    unfold det at hdet
    grobner

private def lexLE (u v : Vec) : Prop :=
  u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2 ≤ v.2)

private theorem lexTotal (u v : Vec) : lexLE u v ∨ lexLE v u := by
  unfold lexLE
  omega

private theorem orderedMiddle (u v w : Vec) (hu : lexLE u w) (hv : lexLE w v)
    (hdet : det u v w = 0) : ∃ d r s : Int, Bary u v w w 1 d r s 0 := by
  unfold lexLE at hu hv
  by_cases hx : u.1 = v.1
  · have hxw : u.1 = w.1 := by omega
    have huy : u.2 ≤ w.2 := by omega
    have hvy : w.2 ≤ v.2 := by omega
    by_cases hy : u.2 = v.2
    · have hwu : w = u := Prod.ext (by omega) (by omega)
      subst w
      exact ⟨1, 1, 0, ⟨by decide, by decide, by decide, by decide, rfl,
        by simp [mix], by simp [mix]⟩⟩
    · have hd' : det (u.2,u.1) (v.2,v.1) (w.2,w.1) = 0 := by
        unfold det at hdet ⊢
        dsimp
        grobner
      obtain ⟨d,r,s,P⟩ := betweenX (u.2,u.1) (v.2,v.1) (w.2,w.1) huy hvy (by omega) hd'
      exact ⟨d,r,s,⟨P.pos, P.ha, P.hb, P.hc, P.total, P.y, P.x⟩⟩
  · exact betweenX u v w (by omega) (by omega) (by omega) hdet

private theorem refineCollinear {E : Vec → Nat} (hE : Convex E)
    {u v w h : Vec} {m : Nat} {D a b c : Int} (hm : 0 < m)
    (H : Bary u v w h m D a b c) (hdet : det u v w = 0) : Refined E u v w h m D a b c := by
  have ordered {U V W : Vec} {A B C : Int}
      (H' : Bary U V W h m D A B C) (hu : lexLE U W) (hv : lexLE W V)
      (hd : det U V W = 0) : Refined E U V W h m D A B C := by
    obtain ⟨d,r,s,P⟩ := orderedMiddle U V W hu hv hd
    exact refineWithMiddle hE hm H' P
  have hc (U V W : Vec) (hd : det U V W = 0) : det V W U = 0 := by rwa [det_cycle]
  have hs (U V W : Vec) (hd : det U V W = 0) : det U W V = 0 := by rw [det_swap, hd, Int.neg_zero]
  rcases lexTotal u v with huv | hvu <;> rcases lexTotal v w with hvw | hwv
  · exact Refined.unswap (ordered H.swap huv hvw (hs _ _ _ hdet))
  · rcases lexTotal u w with huw | hwu
    · exact ordered H huw hwv hdet
    · exact Refined.uncycle (Refined.uncycle
        (Refined.unswap (ordered H.cycle.cycle.swap hwu huv (hs _ _ _ (hc _ _ _ (hc _ _ _ hdet))))))
  · rcases lexTotal u w with huw | hwu
    · exact Refined.uncycle (ordered H.cycle hvu huw (hc _ _ _ hdet))
    · exact Refined.uncycle (Refined.unswap (ordered H.cycle.swap hvw hwu (hs _ _ _ (hc _ _ _ hdet))))
  · exact Refined.uncycle (Refined.uncycle
      (ordered H.cycle.cycle hwv hvu (hc _ _ _ (hc _ _ _ hdet))))

private theorem refineTriangle {E : Vec → Nat} (hE : Convex E)
    {u v w h : Vec} {m : Nat} {D a b c : Int} (hm : 0 < m)
    (H : Bary u v w h m D a b c) : Refined E u v w h m D a b c := by
  have positive {U V W : Vec} {A B C : Int} (H' : Bary U V W h m D A B C)
      (hd : 0 < det U V W) : Refined E U V W h m D A B C :=
    refinePositive E hE h m D (det U V W).toNat U V W A B C
      (Int.toNat_of_nonneg (Int.le_of_lt hd)).symm (by omega) H'
  by_cases hp : 0 < det u v w
  · exact positive H hp
  by_cases hn : det u v w < 0
  · exact Refined.unswap (positive H.swap (by rw [det_swap]; omega))
  · exact refineCollinear hE hm H (by omega)

/-- Integer decomposition of a rational point of a lattice triangle, with a cost bound
given by the original barycentric interpolation. Multiplicities sum to the prescribed count. -/
theorem triangle_refine {E : Vec → Nat} (hE : Convex E) (u v w h : Vec)
    {m D a b c : Nat} (hm : 0 < m) (hD : 0 < D) (hs : a + b + c = D)
    (hx : (m : Int) * ((a : Int)*u.1 + (b : Int)*v.1 + (c : Int)*w.1) = (D : Int)*h.1)
    (hy : (m : Int) * ((a : Int)*u.2 + (b : Int)*v.2 + (c : Int)*w.2) = (D : Int)*h.2) :
    ∃ points : List (Nat × Vec), weight points = m ∧
      weightedX points = h.1 ∧ weightedY points = h.2 ∧
      D * weightedEnergy E points ≤ m * (a * E u + b * E v + c * E w) ∧
      ∀ q ∈ points, InTriangle u v w q.2 := by
  have H : Bary u v w h m D a b c :=
    ⟨by omega, Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _, by omega, hx, hy⟩
  obtain ⟨points, hn, hX, hY, he, hi⟩ := refineTriangle hE hm H
  refine ⟨points, hn, hX, hY, ?_, ?_⟩
  · apply Int.ofNat_le.mp
    simpa [mix] using he
  · rintro ⟨n, p⟩ hp
    exact hi n p hp

private def expand (points : List (Nat × Vec)) : List Vec :=
  points.flatMap fun (n, p) => List.replicate n p

private theorem expandSpec (E : Vec → Nat) (points : List (Nat × Vec)) :
    (expand points).length = weight points ∧
    ((expand points).map Prod.fst).sum = weightedX points ∧
    ((expand points).map Prod.snd).sum = weightedY points ∧
    ((expand points).map E).sum = weightedEnergy E points := by
  induction points with
  | nil => simp [expand, weight, weightedX, weightedY, weightedEnergy]
  | cons entry entries ih =>
    obtain ⟨n, p⟩ := entry
    obtain ⟨hlen, hx, hy, hE⟩ := ih
    simp [expand, weight, weightedX, weightedY, weightedEnergy,
      List.sum_append, List.sum_replicate_int, List.sum_replicate_nat] at *
    exact ⟨hx, hy, hE⟩

/-- The expanded decomposition contains exactly `m` lattice points, with repetitions allowed. -/
theorem triangle_refine_list {E : Vec → Nat} (hE : Convex E) (u v w h : Vec)
    {m D a b c : Nat} (hm : 0 < m) (hD : 0 < D) (hs : a + b + c = D)
    (hx : (m : Int) * ((a : Int)*u.1 + (b : Int)*v.1 + (c : Int)*w.1) = (D : Int)*h.1)
    (hy : (m : Int) * ((a : Int)*u.2 + (b : Int)*v.2 + (c : Int)*w.2) = (D : Int)*h.2) :
    ∃ points : List Vec, points.length = m ∧
      (points.map Prod.fst).sum = h.1 ∧ (points.map Prod.snd).sum = h.2 ∧
      D * (points.map E).sum ≤ m * (a * E u + b * E v + c * E w) ∧
      ∀ p ∈ points, InTriangle u v w p := by
  obtain ⟨points, hn, hX, hY, he, hi⟩ := triangle_refine hE u v w h hm hD hs hx hy
  obtain ⟨en, eX, eY, ee⟩ := expandSpec E points
  refine ⟨expand points, en.trans hn, eX.trans hX, eY.trans hY, by simpa only [ee] using he, ?_⟩
  intro p hp
  obtain ⟨⟨n, q⟩, hq, hrep⟩ := List.mem_flatMap.mp hp
  have hpq : p = q := (List.mem_replicate.mp hrep).2
  subst p
  exact hi (n,q) hq

/-- A lattice point of the `m`-fold dilation decomposes into `m` points of the triangle. -/
theorem triangle_normality (u v w h : Vec)
    {m D a b c : Nat} (hm : 0 < m) (hD : 0 < D) (hs : a + b + c = D)
    (hx : (m : Int) * ((a : Int)*u.1 + (b : Int)*v.1 + (c : Int)*w.1) = (D : Int)*h.1)
    (hy : (m : Int) * ((a : Int)*u.2 + (b : Int)*v.2 + (c : Int)*w.2) = (D : Int)*h.2) :
    ∃ points : List Vec, points.length = m ∧
      (points.map Prod.fst).sum = h.1 ∧ (points.map Prod.snd).sum = h.2 ∧
      ∀ p ∈ points, InTriangle u v w p := by
  have convexZero : Convex (fun _ => 0) := by simp [Convex]
  obtain ⟨points, hn, hX, hY, _, hi⟩ := triangle_refine_list convexZero u v w h hm hD hs hx hy
  exact ⟨points, hn, hX, hY, hi⟩

end ReeveTails.Planar
