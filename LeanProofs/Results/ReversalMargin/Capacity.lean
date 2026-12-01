import LeanProofs.Results.ReversalMargin.Proof

namespace LeanProofs.Results.ReversalMargin

structure MarginRow (D : Nat) where
  aTrials : Nat
  bTrials : Nat
  aWins : Nat
  bLosses : Nat
  aNonempty : 0 < aTrials
  bNonempty : 0 < bTrials
  aValid : aWins ≤ aTrials
  bValid : bLosses ≤ bTrials
  lead : (D + 1) * (aTrials * bTrials) ≤ D * (aWins * bTrials + bLosses * aTrials)

def MarginRow.flip {D : Nat} (s : MarginRow D) : MarginRow D where
  aTrials := s.bTrials
  bTrials := s.aTrials
  aWins := s.bLosses
  bLosses := s.aWins
  aNonempty := s.bNonempty
  bNonempty := s.aNonempty
  aValid := s.bValid
  bValid := s.aValid
  lead := by simpa [Nat.mul_comm s.aTrials s.bTrials, Nat.add_comm] using s.lead

inductive Tables (D : Nat) (accepts : MarginRow D → Prop) : Nat → Nat → Nat → Nat → Prop
  | nil : Tables D accepts 0 0 0 0
  | cons {n a b c : Nat} (s : MarginRow D) (hs : accepts s) (tail : Tables D accepts n a b c) :
      Tables D accepts (n + 1) (a + s.aTrials) (b + s.bTrials) (c + (s.aWins + s.bLosses))

def MarginReversal (D n N g : Nat) : Prop :=
  ∃ c, Tables D (fun _ => True) n N N c ∧ c + g ≤ N

def SingletonShort {D : Nat} (s : MarginRow D) : Prop :=
  (s.aTrials = 1 ∧ s.aWins = 1) ∨ (s.bTrials = 1 ∧ s.bLosses = 1)

def SingletonReversal (D n N g : Nat) : Prop :=
  ∃ c, Tables D SingletonShort n N N c ∧ c + g ≤ N

private theorem long_capacity {D : Nat} (hD : 0 < D) (s : MarginRow D)
    (h : s.bTrials ≤ s.aTrials) :
    ∃ d, 0 < d ∧ s.aTrials ≤ D*d ∧ s.aWins + s.bLosses = s.bTrials + d := by
  let t := s.bTrials - s.bLosses
  have ht : s.bLosses + t = s.bTrials := by dsimp [t]; have := s.bValid; omega
  have ht' : D * (s.bLosses * s.aTrials) + D * (t * s.aTrials) =
      D * (s.aTrials * s.bTrials) := by
    rw [← Nat.mul_add, ← Nat.add_mul, ht, Nat.mul_comm s.bTrials]
  have hr := s.lead
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add] at hr
  have hr' : s.aTrials * s.bTrials + D * (t * s.aTrials) ≤ D * (s.aWins * s.bTrials) := by
    omega
  have hm := Nat.mul_le_mul_left D (Nat.mul_le_mul_left t h)
  have hc : (s.aTrials + D*t) * s.bTrials ≤ (D*s.aWins) * s.bTrials := by
    simp only [Nat.add_mul, Nat.mul_assoc]
    omega
  have hu := Nat.le_of_mul_le_mul_right hc s.bNonempty
  have htu : t ≤ s.aWins := Nat.le_of_mul_le_mul_left (by omega) hD
  refine ⟨s.aWins - t, ?_, ?_, by omega⟩
  · have hp := s.aNonempty
    have hz : s.aWins ≠ t := by intro he; rw [he] at hu; omega
    omega
  · rw [Nat.mul_sub]
    omega

private theorem accounts {D n a b c : Nat} {accepts : MarginRow D → Prop}
    (hD : 0 < D) (table : Tables D accepts n a b c) :
    ∃ m l k j, m + l = n ∧
      a ≤ n + m*(D-1) + D*k ∧ b ≤ n + l*(D-1) + D*j ∧
      c = 2*n + k + j ∧ (m = 0 → a ≤ c) ∧ (l = 0 → b ≤ c) ∧ n ≤ a ∧ n ≤ b := by
  induction table with
  | nil => exact ⟨0, 0, 0, 0, by simp⟩
  | @cons n a b c s _ tail ih =>
    obtain ⟨m, l, k, j, hn, ha, hb, hc, hma, hlb, hna, hnb⟩ := ih
    have hap := s.aNonempty
    have hbp := s.bNonempty
    by_cases h : s.bTrials ≤ s.aTrials
    · obtain ⟨d, hd, hcap, hcost⟩ := long_capacity hD s h
      have hsmall := Nat.le_mul_of_pos_left (m := s.bTrials - 1) hD
      have heq : D*(d-1) + D = D*d := by rw [← Nat.mul_succ]; congr 1; omega
      refine ⟨m+1, l, k+(d-1), j+(s.bTrials-1), by omega, ?_, ?_, by omega,
        by omega, ?_, by omega, by omega⟩
      · simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add]
        omega
      · rw [Nat.mul_add]
        omega
      · intro hz
        have := hlb hz
        omega
    · obtain ⟨d, hd, hcap, hcost⟩ := long_capacity hD s.flip (by dsimp [MarginRow.flip]; omega)
      dsimp [MarginRow.flip] at hcap hcost
      have hsmall := Nat.le_mul_of_pos_left (m := s.aTrials - 1) hD
      have heq : D*(d-1) + D = D*d := by rw [← Nat.mul_succ]; congr 1; omega
      refine ⟨m, l+1, k+(s.aTrials-1), j+(d-1), by omega, ?_, ?_, by omega,
        ?_, by omega, by omega, by omega⟩
      · rw [Nat.mul_add]
        omega
      · simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add]
        omega
      · intro hz
        have := hma hz
        omega

private theorem Tables.swap {D n a b c : Nat} (table : Tables D SingletonShort n a b c) :
    Tables D SingletonShort n b a c := by
  induction table with
  | nil => exact .nil
  | cons s hs _ ih =>
    have hflip : SingletonShort s.flip := by simpa [SingletonShort, MarginRow.flip, Or.comm] using hs
    simpa [MarginRow.flip, Nat.add_comm s.bLosses s.aWins] using Tables.cons s.flip hflip ih

private theorem Tables.unrestrict {D n a b c : Nat} {accepts : MarginRow D → Prop}
    (table : Tables D accepts n a b c) : Tables D (fun _ => True) n a b c := by
  induction table with
  | nil => exact .nil
  | cons s _ _ ih => exact .cons s trivial ih

private theorem Tables.append {D n a b c m x y z : Nat} {accepts : MarginRow D → Prop}
    (left : Tables D accepts n a b c) (right : Tables D accepts m x y z) :
    Tables D accepts (n+m) (a+x) (b+y) (c+z) := by
  induction right with
  | nil => simpa using left
  | cons s hs _ ih => simpa only [Nat.add_assoc] using Tables.cons s hs ih

private theorem long_row {D x k : Nat} (hD : 0 < D) (hx : x ≤ D-1 + D*k) :
    ∃ s : MarginRow D, s.aTrials = 1+x ∧ s.bTrials = 1 ∧ s.bLosses = 1 ∧ s.aWins + s.bLosses ≤ 2+k := by
  let a := 1+x
  let u := min a (1+k)
  have hau : a ≤ D*u := by
    by_cases h : a ≤ 1+k
    · rw [show u = a from Nat.min_eq_left h]
      exact Nat.le_mul_of_pos_left (m := a) hD
    · rw [show u = 1+k from Nat.min_eq_right (by omega), Nat.mul_add, Nat.mul_one]
      dsimp [a]; omega
  let s : MarginRow D := ⟨a, 1, u, 1, by dsimp [a]; omega, by omega, Nat.min_le_left .., by omega,
    by simp only [Nat.mul_one, Nat.one_mul, Nat.add_mul, Nat.mul_add]; omega⟩
  exact ⟨s, rfl, rfl, rfl, by dsimp [s]; have := Nat.min_le_right a (1+k); dsimp [u]; omega⟩

private theorem block {D m r k : Nat} (hD : 0 < D) (h : r ≤ m*(D-1) + D*k)
    (hzero : m = 0 → r = 0) : ∃ c ≤ 2*m+k, Tables D SingletonShort m (m+r) m c := by
  induction m generalizing r k with
  | zero => simpa [hzero rfl] using (show ∃ c ≤ k, Tables D SingletonShort 0 0 0 c from ⟨0, by omega, .nil⟩)
  | succ m ih =>
    let x := min r (D-1+D*k)
    let y := r-x
    have hx : x ≤ D-1+D*k := Nat.min_le_right ..
    have hxy : x+y = r := by dsimp [y]; have := Nat.min_le_left r (D-1+D*k); omega
    have hy : y ≤ m*(D-1) := by
      simp only [Nat.succ_mul] at h
      dsimp [y, x]
      omega
    obtain ⟨c, hc, ht⟩ := ih (r := y) (k := 0) (by simpa using hy) (by intro hz; simp [hz] at hy; omega)
    obtain ⟨s, ha, hb, hv, hs⟩ := long_row hD hx
    refine ⟨c+(s.aWins+s.bLosses), by omega, ?_⟩
    have row := Tables.cons s (Or.inr ⟨hb, hv⟩ : SingletonShort s) ht
    rw [ha, hb, show m + y + (1 + x) = m + 1 + r by omega] at row
    exact row

def Capacity (D n N g : Nat) : Prop :=
  n ≤ N ∧ ∃ m l k j,
    0 < m ∧ 0 < l ∧ m+l = n ∧
    N-n ≤ m*(D-1) + D*k ∧ N-n ≤ l*(D-1) + D*j ∧
    2*n+k+j+g ≤ N

private theorem singleton_of_capacity {D n N g : Nat} (hD : 0 < D) :
    Capacity D n N g → SingletonReversal D n N g := by
  rintro ⟨hn, m, l, k, j, hm, hl, hml, ha, hb, hc⟩
  obtain ⟨x, hx, ht⟩ := block hD ha (by omega)
  obtain ⟨y, hy, hu⟩ := block hD hb (by omega)
  have table := ht.append hu.swap
  refine ⟨x+y, ?_, by omega⟩
  rw [hml, show m + (l + (N-n)) = N by omega, show m + (N-n) + l = N by omega] at table
  exact table

theorem capacity_iff (D n N g : Nat) (hD : 0 < D) (hg : 0 < g) :
    MarginReversal D n N g ↔ Capacity D n N g := by
  constructor
  · rintro ⟨c, table, hg'⟩
    obtain ⟨m, l, k, j, hn, ha, hb, hc, hma, hlb, hna, _⟩ := accounts hD table
    refine ⟨hna, m, l, k, j, ?_, ?_, hn, by omega, by omega, by omega⟩
    · by_cases hz : m = 0
      · have := hma hz; omega
      · omega
    · by_cases hz : l = 0
      · have := hlb hz; omega
      · omega
  · intro h
    obtain ⟨c, table, hc⟩ := singleton_of_capacity hD h
    exact ⟨c, table.unrestrict, hc⟩

theorem singleton_iff (D n N g : Nat) (hD : 0 < D) (hg : 0 < g) :
    MarginReversal D n N g ↔ SingletonReversal D n N g := by
  constructor
  · exact fun h => singleton_of_capacity hD ((capacity_iff D n N g hD hg).1 h)
  · rintro ⟨c, table, hc⟩
    exact ⟨c, table.unrestrict, hc⟩

def extraCost (D r m : Nat) : Nat := (r - m*(D-1) + (D-1)) / D

theorem extraCost_le_iff {D r m k : Nat} (hD : 0 < D) :
    extraCost D r m ≤ k ↔ r ≤ m*(D-1) + D*k := by
  unfold extraCost
  rw [Nat.div_le_iff_le_mul hD, Nat.mul_comm k D]
  omega

theorem split_iff (D n N g : Nat) (hD : 0 < D) (hg : 0 < g) :
    MarginReversal D n N g ↔ n ≤ N ∧ ∃ m, 0 < m ∧ m < n ∧
      2*n + extraCost D (N-n) m + extraCost D (N-n) (n-m) + g ≤ N := by
  rw [capacity_iff D n N g hD hg]
  constructor
  · rintro ⟨hn, m, l, k, j, hm, hl, hml, ha, hb, hc⟩
    have ea := (extraCost_le_iff hD).2 ha
    have eb := (extraCost_le_iff hD).2 hb
    rw [show l = n-m by omega] at eb
    exact ⟨hn, m, hm, by omega, by omega⟩
  · rintro ⟨hn, m, hm, hmn, hc⟩
    exact ⟨hn, m, n-m, _, _, hm, by omega, by omega,
      (extraCost_le_iff hD).1 (Nat.le_refl _), (extraCost_le_iff hD).1 (Nat.le_refl _), hc⟩

theorem strict_iff_exists_reciprocal (N g : Nat) (hg : 0 < g) :
    Reversal N g ↔ ∃ D, 0 < D ∧ MarginReversal D 2 N g := by
  rw [reversal_iff N g hg]
  constructor
  · intro h
    have hN : 0 < N := by omega
    refine ⟨N, hN, (capacity_iff N 2 N g hN hg).2 ?_⟩
    exact ⟨by omega, 1, 1, 0, 0, by omega, by omega, by omega,
      by simp; omega, by simp; omega, by omega⟩
  · rintro ⟨D, hD, h⟩
    obtain ⟨_, _, _, k, j, _, _, _, _, _, hc⟩ := (capacity_iff D 2 N g hD hg).1 h
    omega

theorem even_split_within_one {D q r m l : Nat} (hD : 0 < D) (hsplit : m+l = 2*q) :
    2*extraCost D r q ≤ extraCost D r m + extraCost D r l + 1 := by
  let z := extraCost D r q
  change 2*z ≤ _
  by_cases hz : z = 0
  · omega
  by_cases hb : 2*z ≤ extraCost D r m + extraCost D r l + 1
  · exact hb
  have hm := (extraCost_le_iff (D := D) (r := r) (m := m) hD).1 (Nat.le_refl _)
  have hl := (extraCost_le_iff (D := D) (r := r) (m := l) hD).1 (Nat.le_refl _)
  have hsum : m*(D-1) + l*(D-1) = 2*(q*(D-1)) := by
    rw [← Nat.add_mul, hsplit, Nat.mul_assoc]
  have hstrict : q*(D-1) + D*(z-1) < r := by
    have hnot : ¬ z ≤ z-1 := by omega
    have hcontra := mt (extraCost_le_iff (D := D) (r := r) (m := q) (k := z-1) hD).2 hnot
    omega
  have hmul := Nat.mul_le_mul_left D (show extraCost D r m + extraCost D r l ≤ 2*(z-1) by omega)
  rw [Nat.mul_add, ← Nat.mul_assoc D 2, Nat.mul_comm D 2, Nat.mul_assoc] at hmul
  omega

theorem four_strata_rounding (D g : Nat) (hD : 4 ≤ D) (hg : 0 < g) :
    MarginReversal D 4 (2*D+3) g ↔ g+6 ≤ 2*D := by
  rw [capacity_iff _ _ _ _ (by omega) hg]
  constructor
  · rintro ⟨_, m, l, k, j, _, _, _, ha, hb, hc⟩
    have hsum : m*(D-1) + l*(D-1) = 4*(D-1) := by rw [← Nat.add_mul, show m+l=4 by omega]
    have hpos : 0 < k+j := by
      by_cases hk : k+j = 0
      · have hk' : k = 0 := by omega
        have hj' : j = 0 := by omega
        simp [hk', hj'] at ha hb
        omega
      · omega
    omega
  · intro h
    refine ⟨by omega, 1, 3, 1, 0, by omega, by omega, by omega, ?_, ?_, by omega⟩
    all_goals simp only [Nat.one_mul, Nat.mul_one, Nat.mul_zero, Nat.add_zero]; omega

theorem four_strata_balanced_cost (D : Nat) (hD : 4 ≤ D) :
    extraCost D (2*D-1) 2 = 1 := by
  have h := (extraCost_le_iff (D := D) (r := 2*D-1) (m := 2) (k := 1) (by omega)).2
    (by rw [Nat.mul_one]; omega)
  have hne : extraCost D (2*D-1) 2 ≠ 0 := by
    intro hz
    have hc := (extraCost_le_iff (D := D) (r := 2*D-1) (m := 2) (k := 0) (by omega)).1 (by omega)
    rw [Nat.mul_zero, Nat.add_zero] at hc
    omega
  omega

end LeanProofs.Results.ReversalMargin
