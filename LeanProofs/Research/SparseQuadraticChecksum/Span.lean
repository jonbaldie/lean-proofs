import LeanProofs.Research.SparseQuadraticChecksum.Proof

namespace LeanProofs.Research.SparseQuadraticChecksum

/-- A nonzero correction at three distinct increasing sites with the indicated span. -/
def AtSpan (m cap span : Nat) : Prop :=
  ∃ (p q : Nat) (x y z : Int),
    0 < p ∧ 0 < q ∧ p + q = span ∧ (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
    x.natAbs ≤ cap ∧ y.natAbs ≤ cap ∧ z.natAbs ≤ cap ∧
    Invisible p q m x y z

def MinimumSpan (m cap span : Nat) : Prop :=
  AtSpan m cap span ∧ ∀ s, AtSpan m cap s → span ≤ s

def SpanAtMost (m cap bound : Nat) : Prop :=
  ∃ s ≤ bound, AtSpan m cap s

def Squarefree (m : Nat) : Prop := ∀ d, d * d ∣ m → d = 1

def LeastDivisor (m l : Nat) : Prop :=
  2 ≤ l ∧ l ∣ m ∧ ∀ d, 2 ≤ d → d ∣ m → l ≤ d

private theorem gcd_bezout (d e : Nat) :
    ∃ u v : Int, u * (d : Int) + v * (e : Int) = (d.gcd e : Int) := by
  by_cases hd : d = 0
  · subst d
    exact ⟨0, 1, by simp⟩
  · obtain ⟨u, v, huv⟩ := gcd_bezout (e % d) d
    have hmod : ((e % d : Nat) : Int) + (d : Int) * ((e / d : Nat) : Int) = (e : Int) := by
      simpa only [Int.natCast_add, Int.natCast_mul] using
        congrArg (fun k : Nat => (k : Int)) (Nat.mod_add_div e d)
    refine ⟨v - ((e / d : Nat) : Int) * u, u, ?_⟩
    rw [Nat.gcd_rec d e]
    grind
termination_by d
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero hd)

theorem atSpan_iff (m cap span : Nat) :
    AtSpan m cap span ↔
      ∃ g a b t : Nat, 0 < g ∧ 0 < a ∧ 0 < b ∧ 0 < t ∧ a.Coprime b ∧
        span = g * (a + b) ∧ (a + b) * t ≤ cap ∧
        m ∣ g * g * (a * b * (a + b) * t) := by
  constructor
  · rintro ⟨p, q, x, y, z, hp, hq, rfl, hne, _, hycap, _, hs, hl, hquad⟩
    obtain ⟨g, a, b, hg, hab, rfl, rfl⟩ :=
      Nat.exists_coprime' (Nat.gcd_pos_of_pos_left q hp)
    have ha : 0 < a := by cases a <;> simp_all
    have hb : 0 < b := by cases b <;> simp_all
    obtain ⟨u, v, huv⟩ := gcd_bezout a b
    rw [hab.gcd_eq_one] at huv
    push_cast at hl hquad
    have hred : (a : Int)*y+((a : Int)+b)*z = 0 := by
      apply Int.eq_of_mul_eq_mul_left (a := (g : Int)) (by omega)
      grind
    obtain ⟨hx, hy, hz⟩ := primitive_line a b u v x y z huv hs hred
    let w := u*z+v*x
    change x = (b : Int)*w at hx
    change y = -((a : Int)+b)*w at hy
    change z = (a : Int)*w at hz
    have hw : w ≠ 0 := by
      intro h0
      rw [h0, Int.mul_zero] at hx hy hz
      simp_all
    have hq' : (m : Int) ∣ ((g : Int)*(g : Int)*((a : Int)*b*((a : Int)+b)*w)) := by
      rw [hy, hz] at hquad
      have heq : (a : Int)*g*((a : Int)*g)*(-((a : Int)+b)*w) +
          ((a : Int)*g+(b : Int)*g)*((a : Int)*g+(b : Int)*g)*((a : Int)*w) =
          (g : Int)*g*((a : Int)*b*((a : Int)+b)*w) := by grind
      rwa [heq] at hquad
    refine ⟨g, a, b, w.natAbs, hg, ha, hb, Int.natAbs_pos.mpr hw, hab, ?_, ?_, ?_⟩
    · grind
    · simpa [hy, Int.natAbs_mul, ← Int.natCast_add] using hycap
    · simpa [Int.natAbs_mul, ← Int.natCast_add] using Int.ofNat_dvd_left.mp hq'
  · rintro ⟨g, a, b, t, hg, ha, hb, ht, _, rfl, hc, hd⟩
    refine ⟨g*a, g*b, (b : Int)*t, -((a : Int)+b)*t, (a : Int)*t,
      Nat.mul_pos hg ha, Nat.mul_pos hg hb, by grind, ?_, ?_, ?_, ?_, ?_⟩
    · left
      exact Int.mul_ne_zero (by omega) (by omega)
    · simpa [Int.natAbs_mul] using
        Nat.le_trans (Nat.mul_le_mul_right t (show b ≤ a + b by omega)) hc
    · simpa [Int.natAbs_mul, ← Int.natCast_add] using hc
    · simpa [Int.natAbs_mul] using
        Nat.le_trans (Nat.mul_le_mul_right t (show a ≤ a + b by omega)) hc
    · refine ⟨by grind, ?_, ?_⟩
      · push_cast
        grind
      · have hd' : (m : Int) ∣ (↑(g * g * (a * b * (a + b) * t)) : Int) :=
          Int.ofNat_dvd_left.mpr (by simpa [Int.natAbs_mul, ← Int.natCast_add] using hd)
        push_cast at hd' ⊢
        have heq : (g : Int)*a*((g : Int)*a)*(-((a : Int)+b)*t) +
            ((g : Int)*a+(g : Int)*b)*((g : Int)*a+(g : Int)*b)*((a : Int)*t) =
            (g : Int)*g*((a : Int)*b*((a : Int)+b)*t) := by grind
        rwa [heq]

private theorem exists_least {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ k, P k → n ≤ k := by
  classical
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hsmall : ∃ k < n, P k
    · obtain ⟨k, hk, hpk⟩ := hsmall
      exact ih k hk hpk
    · exact ⟨n, hn, fun k hk => Nat.le_of_not_gt (fun hkn => hsmall ⟨k, hkn, hk⟩)⟩

theorem leastDivisor_exists {m : Nat} (hm : 2 ≤ m) : ∃ l, LeastDivisor m l := by
  obtain ⟨l, ⟨hl, hdiv⟩, hmin⟩ := exists_least ⟨m, hm, Nat.dvd_refl m⟩
    (P := fun d => 2 ≤ d ∧ d ∣ m)
  exact ⟨l, hl, hdiv, fun d hd hdvd => hmin d ⟨hd, hdvd⟩⟩

theorem equal_gap_witness {m cap g : Nat} (hg : 0 < g) (hc : 2 ≤ cap)
    (hm : m ∣ g * g * 2) : AtSpan m cap (2 * g) := by
  exact (atSpan_iff ..).mpr ⟨g, 1, 1, 1, hg, by decide, by decide, by decide,
    by decide, Nat.mul_comm .., by simpa, by simpa using hm⟩

theorem minimumSpan_exists {m cap : Nat} (hm : 0 < m) (hc : 2 ≤ cap) :
    ∃ s, MinimumSpan m cap s :=
  exists_least ⟨2*m, equal_gap_witness hm hc ⟨m * 2, by grind⟩⟩

theorem atSpan_two_iff {m s : Nat} (hodd : m % 2 = 1) :
    AtSpan m 2 s ↔ ∃ g, 0 < g ∧ s = 2 * g ∧ m ∣ g * g := by
  have hcop : m.Coprime 2 := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec 2 m, hodd, Nat.gcd_one_left]
  constructor
  · intro hs
    obtain ⟨g, a, b, t, hg, ha, hb, ht, _, hs, hc, hd⟩ := (atSpan_iff ..).mp hs
    have hab : a + b ≤ 2 := Nat.le_trans (Nat.le_mul_of_pos_right _ ht) hc
    have ha' : a = 1 := by omega
    have hb' : b = 1 := by omega
    subst a b
    have ht' : t = 1 := by omega
    subst t
    exact ⟨g, hg, by rw [hs, Nat.mul_comm],
      hcop.dvd_of_dvd_mul_right (by simpa using hd)⟩
  · rintro ⟨g, hg, rfl, hd⟩
    exact equal_gap_witness hg (by decide) (Nat.dvd_mul_right_of_dvd hd 2)

theorem minimumSpan_two_iff {m g : Nat} (hodd : m % 2 = 1) :
    MinimumSpan m 2 (2*g) ↔ 0 < g ∧ m ∣ g*g ∧
      ∀ k, 0 < k → m ∣ k*k → g ≤ k := by
  constructor
  · rintro ⟨hs, hmin⟩
    obtain ⟨a, ha, he, hd⟩ := (atSpan_two_iff hodd).mp hs
    have hga : g = a := by omega
    subst a
    refine ⟨ha, hd, fun k hk hkd => ?_⟩
    have := hmin (2*k) ((atSpan_two_iff hodd).mpr ⟨k, hk, rfl, hkd⟩)
    omega
  · rintro ⟨hg, hd, hmin⟩
    refine ⟨(atSpan_two_iff hodd).mpr ⟨g, hg, rfl, hd⟩, ?_⟩
    intro s hs
    obtain ⟨k, hk, rfl, hkd⟩ := (atSpan_two_iff hodd).mp hs
    have := hmin k hk hkd
    omega

private theorem squarefree_cancel {m a b : Nat} (hsf : Squarefree m) (hab : a ∣ b)
    (h : m ∣ a * b) : m ∣ b := by
  obtain ⟨k, c, hkc, hm, hb⟩ := Nat.exists_coprime m b
  let g := Nat.gcd m b
  have hmpos : 0 < m := by
    cases m with
    | zero => have := hsf 2 (Nat.dvd_zero 4); omega
    | succ m => omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b hmpos
  change m = k * g at hm
  change b = c * g at hb
  have hd : k * g ∣ (a * c) * g := by rw [Nat.mul_assoc, ← hb, ← hm]; exact h
  have hk : k ∣ a := hkc.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_right hg hd)
  have hkg : k ∣ g := Nat.dvd_gcd (show k ∣ m from ⟨g, hm⟩) (Nat.dvd_trans hk hab)
  have hk1 : k = 1 := hsf k (by rw [hm]; exact Nat.mul_dvd_mul_left k hkg)
  rw [hm, hb, hk1, Nat.one_mul]
  exact Nat.dvd_mul_left ..

private theorem coprime_below {m l n : Nat} (hl : LeastDivisor m l)
    (hn : 0 < n) (hlt : n < l) : m.Coprime n := by
  apply Nat.gcd_eq_one_iff.mpr
  intro d hdm hdn
  have hdn' := Nat.le_of_dvd hn hdn
  have hd0 : d ≠ 0 := by intro hz; subst d; simp [Nat.ne_of_gt hn] at hdn
  by_cases h : 2 ≤ d
  · have := hl.2.2 d h hdm
    omega
  · omega

theorem squarefree_span_dvd {m l B s : Nat} (hsf : Squarefree m)
    (hl : LeastDivisor m l) (hB : B ≤ l) (hs : AtSpan m B s) : m ∣ s := by
  obtain ⟨g, a, b, t, _, ha, hb, ht, _, rfl, hc, hd⟩ := (atSpan_iff ..).mp hs
  have hsum : a + b ≤ l := Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_right _ ht) hc) hB
  have htwot : 2 * t ≤ l := Nat.le_trans
    (Nat.mul_le_mul_right t (show 2 ≤ a + b by omega)) (Nat.le_trans hc hB)
  have hco := ((coprime_below hl ha (by omega)).mul_right
    (coprime_below hl hb (by omega))).mul_right (coprime_below hl ht (by omega))
  have hd' : m ∣ (g * (g * (a + b))) * (a * b * t) := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hd
  exact squarefree_cancel hsf (Nat.dvd_mul_right ..) (hco.dvd_of_dvd_mul_right hd')

private theorem scale_dvd_below {m l g a b t : Nat} (hsf : Squarefree m)
    (hl : LeastDivisor m l) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hab : a + b < l) (htl : t < l) (hd : m ∣ g * g * (a * b * (a + b) * t)) :
    m ∣ g := by
  have hco := (((coprime_below hl ha (by omega)).mul_right
    (coprime_below hl hb (by omega))).mul_right
    (coprime_below hl (by omega) hab)).mul_right (coprime_below hl ht htl)
  exact squarefree_cancel hsf (Nat.dvd_refl g) (hco.dvd_of_dvd_mul_right hd)

theorem squarefree_below {m l B : Nat} (hm : 0 < m) (hsf : Squarefree m)
    (hl : LeastDivisor m l) (hB : 2 ≤ B) (hlt : B < l) : MinimumSpan m B (2*m) := by
  refine ⟨equal_gap_witness hm hB ⟨m*2, by grind⟩, ?_⟩
  intro s hs
  obtain ⟨g, a, b, t, hg, ha, hb, ht, _, rfl, hc, hd⟩ := (atSpan_iff ..).mp hs
  have hab : a + b ≤ B := Nat.le_trans (Nat.le_mul_of_pos_right _ ht) hc
  have htB : t ≤ B := Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega)) hc
  have hmg := scale_dvd_below hsf hl ha hb ht (by omega) (by omega) hd
  rw [Nat.mul_comm 2 m]
  exact Nat.mul_le_mul (Nat.le_of_dvd hg hmg) (by omega)

theorem divisor_witness {m d B : Nat} (hm : 0 < m) (hd : 2 ≤ d) (hdvd : d ∣ m)
    (hc : d ≤ B) : AtSpan m B m := by
  obtain ⟨g, rfl⟩ := hdvd
  have hg : 0 < g := by cases g <;> simp_all
  have he : 1 + (d-1) = d := by omega
  refine (atSpan_iff ..).mpr ⟨g, 1, d-1, 1, hg, by decide, by omega, by decide,
    Nat.coprime_one_left _, by rw [he, Nat.mul_comm], by simpa [he], ?_⟩
  refine ⟨g*(d-1), ?_⟩
  rw [he]
  grind

theorem squarefree_at_threshold {m l : Nat} (hm : 0 < m) (hsf : Squarefree m)
    (hl : LeastDivisor m l) : MinimumSpan m l m := by
  refine ⟨divisor_witness hm hl.1 hl.2.1 (Nat.le_refl _), ?_⟩
  intro s hs
  have hpos : 0 < s := by obtain ⟨p, q, _, _, _, hp, _, rfl, _⟩ := hs; omega
  exact Nat.le_of_dvd hpos (squarefree_span_dvd hsf hl (Nat.le_refl _) hs)

theorem squarefree_short_iff {m l B : Nat} (hm : 0 < m) (hsf : Squarefree m)
    (hl : LeastDivisor m l) (hc : 2 ≤ B) : SpanAtMost m B m ↔ l ≤ B := by
  constructor
  · rintro ⟨s, hs, hw⟩
    apply Nat.le_of_not_gt
    intro hlt
    have := (squarefree_below hm hsf hl hc hlt).2 s hw
    omega
  · intro h
    exact ⟨m, Nat.le_refl _, divisor_witness hm hl.1 hl.2.1 h⟩

theorem squarefree_plateau {p n q B : Nat} (hm : 0 < p*n) (hsf : Squarefree (p*n))
    (hp : LeastDivisor (p*n) p) (hq : LeastDivisor n q) (hpB : p ≤ B)
    (hBq : B < q) (hB2p : B < 2*p) : MinimumSpan (p*n) B (p*n) := by
  refine ⟨divisor_witness hm hp.1 hp.2.1 hpB, ?_⟩
  intro s hs
  obtain ⟨g, a, b, t, hg, ha, hb, ht, _, rfl, hc, hd⟩ := (atSpan_iff ..).mp hs
  have hn : n ∣ p*n := Nat.dvd_mul_left ..
  have hnfree : Squarefree n := fun d hd => hsf d (Nat.dvd_trans hd hn)
  have hab : a+b ≤ B := Nat.le_trans (Nat.le_mul_of_pos_right _ ht) hc
  have htB : t ≤ B := Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega)) hc
  have htwot : 2*t ≤ B := Nat.le_trans (Nat.mul_le_mul_right t (show 2 ≤ a+b by omega)) hc
  by_cases hsump : p ≤ a+b
  · have hng := scale_dvd_below hnfree hq ha hb ht (by omega) (by omega) (Nat.dvd_trans hn hd)
    rw [Nat.mul_comm p n]
    exact Nat.mul_le_mul (Nat.le_of_dvd hg hng) hsump
  · have hmg := scale_dvd_below hsf hp ha hb ht (by omega) (by omega) hd
    simpa using Nat.mul_le_mul (Nat.le_of_dvd hg hmg) (show 1 ≤ a+b by omega)

theorem squarefree_second_gap {p n q : Nat} (hm : 0 < p*n) (hsf : Squarefree (p*n))
    (hp : LeastDivisor (p*n) p) (hq : LeastDivisor n q)
    (h : 2*p < q) : MinimumSpan (p*n) (2*p) (2*n) := by
  have hn : n ∣ p*n := Nat.dvd_mul_left ..
  have hnfree : Squarefree n := fun d hd => hsf d (Nat.dvd_trans hd hn)
  have hnpos : 0 < n := by cases n <;> simp_all
  have hppos : 0 < p := by have := hp.1; omega
  refine ⟨(atSpan_iff ..).mpr ⟨n, 1, 1, p, hnpos, by decide, by decide, hppos,
    by decide, Nat.mul_comm .., by simp, ⟨2*n, by grind⟩⟩, ?_⟩
  intro s hs
  obtain ⟨g, a, b, t, hg, ha, hb, ht, _, rfl, hc, hd⟩ := (atSpan_iff ..).mp hs
  have hab : a+b ≤ 2*p := Nat.le_trans (Nat.le_mul_of_pos_right _ ht) hc
  have htB : t ≤ 2*p := Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega)) hc
  have hng := scale_dvd_below hnfree hq ha hb ht (by omega) (by omega) (Nat.dvd_trans hn hd)
  rw [Nat.mul_comm 2 n]
  exact Nat.mul_le_mul (Nat.le_of_dvd hg hng) (by omega)

theorem squarefree_second_divisor {p n q : Nat} (hm : 0 < p*n) (hsf : Squarefree (p*n))
    (hp : LeastDivisor (p*n) p) (hq : LeastDivisor n q)
    (h : q < 2*p) : MinimumSpan (p*n) q n := by
  have hn : n ∣ p*n := Nat.dvd_mul_left ..
  have hnfree : Squarefree n := fun d hd => hsf d (Nat.dvd_trans hd hn)
  have hqn : q ∣ p*n := Nat.dvd_trans hq.2.1 hn
  have hple := hp.2.2 q hq.1 hqn
  have hpq : p < q := by
    by_cases heq : p = q
    · obtain ⟨g, hng⟩ := hq.2.1
      rw [← heq] at hng
      have hs : p*p ∣ p*n := by rw [hng, ← Nat.mul_assoc]; exact Nat.dvd_mul_right ..
      have := hsf p hs
      have := hp.1
      omega
    · omega
  have hw : AtSpan (p*n) q n := by
    obtain ⟨g, hng⟩ := hq.2.1
    have hg : 0 < g := by cases g <;> simp_all
    have hb : 0 < q-p := by omega
    have hco := (coprime_below hp hb (by omega)).coprime_dvd_left hp.2.1
    have hsum : p + (q-p) = q := by omega
    refine (atSpan_iff ..).mpr ⟨g, p, q-p, 1, hg, by omega, hb, by decide, hco,
      by rw [hsum, hng, Nat.mul_comm], by simp [hsum], ⟨g*(q-p), ?_⟩⟩
    rw [hsum, hng]
    grind
  refine ⟨hw, ?_⟩
  intro s hs
  obtain ⟨a, b, x, y, z, ha, hb, he, hne, hx, hy, hz, hs, hl, hd⟩ := hs
  have hnInt : (n : Int) ∣ (↑(p*n) : Int) := Int.ofNat_dvd_left.mpr hn
  have hnew : AtSpan n q s := ⟨a, b, x, y, z, ha, hb, he, hne, hx, hy, hz,
    hs, hl, Int.dvd_trans hnInt hd⟩
  exact Nat.le_of_dvd (by omega) (squarefree_span_dvd hnfree hq (Nat.le_refl q) hnew)

theorem repeated_at_m {m B : Nat} (hm : 0 < m) (hcB : 2 ≤ B) (hn : ¬ Squarefree m) :
    SpanAtMost m B m := by
  classical
  have hex : ∃ d, d*d ∣ m ∧ d ≠ 1 := by simpa [Squarefree] using hn
  obtain ⟨d, ⟨c, rfl⟩, hd⟩ := hex
  have hd2 : 2 ≤ d := by cases d <;> simp_all <;> omega
  have hc : 0 < c := by cases c <;> simp_all
  have hdc : 0 < d*c := Nat.mul_pos (by omega) hc
  refine ⟨2*(d*c), ?_, equal_gap_witness hdc hcB ⟨c*2, by grind⟩⟩
  simpa only [← Nat.mul_assoc] using Nat.mul_le_mul_right (d*c) hd2

theorem short_two_iff_not_squarefree {m : Nat} (hm : 0 < m) (hodd : m % 2 = 1) :
    (∃ s < 2*m, AtSpan m 2 s) ↔ ¬ Squarefree m := by
  constructor
  · rintro ⟨s, hlt, hs⟩ hsf
    obtain ⟨g, hg, rfl, hd⟩ := (atSpan_two_iff hodd).mp hs
    have := Nat.le_of_dvd hg (squarefree_cancel hsf (Nat.dvd_refl g) hd)
    omega
  · intro hn
    obtain ⟨s, hs, hw⟩ := repeated_at_m hm (show 2 ≤ 2 by decide) hn
    exact ⟨s, by omega, hw⟩

theorem cap_two_at_m_iff {m : Nat} (hm : 0 < m) (hodd : m % 2 = 1) :
    SpanAtMost m 2 m ↔ ¬ Squarefree m := by
  constructor
  · rintro ⟨s, hs, hw⟩
    exact (short_two_iff_not_squarefree hm hodd).mp ⟨s, by omega, hw⟩
  · exact repeated_at_m hm (by decide)

theorem factor_of_short_two {m s : Nat} (hm : 1 < m) (hodd : m % 2 = 1)
    (hs : AtSpan m 2 s) (hlt : s < 2*m) :
    1 < m.gcd (s / 2) ∧ m.gcd (s / 2) < m ∧ m.gcd (s / 2) ∣ m := by
  obtain ⟨g, hg, rfl, hd⟩ := (atSpan_two_iff hodd).mp hs
  have he : 2 * g / 2 = g := by omega
  rw [he]
  refine ⟨?_, ?_, Nat.gcd_dvd_left ..⟩
  · have hpos := Nat.gcd_pos_of_pos_left g (show 0 < m by omega)
    by_cases hh : m.gcd g = 1
    · have hco : m.Coprime g := hh
      have hm1 := hco.dvd_of_dvd_mul_right hd
      have := hco.eq_one_of_dvd hm1
      omega
    · omega
  · have := Nat.gcd_le_right m hg
    omega

end LeanProofs.Research.SparseQuadraticChecksum
