import LeanProofs.Results.TripleMoveReachability.Rounding
import LeanProofs.Results.TripleMoveReachability.UnitPath

namespace LeanProofs.TripleMoves

open BufferSafety

structure Grid (c : Nat → Int) where
  last : Nat
  last_pos : 0 < last
  period : Nat → Int
  period_pos : ∀ i, 0 < period i
  scale : ∀ i, c i ≠ 0 → (last : Int) = 2 * ((c i).natAbs : Int) * period i

private theorem common_periods (c : Nat → Int) (n : Nat) :
    ∃ D : Nat, 0 < D ∧ ∀ i, i < n → c i ≠ 0 → ∃ d : Int,
      0 < d ∧ (D : Int) = 2 * ((c i).natAbs : Int) * d := by
  induction n with
  | zero => exact ⟨1, by omega, fun _ hi => by omega⟩
  | succ n ih =>
    obtain ⟨D, hD, hperiod⟩ := ih
    let m := max 1 (c n).natAbs
    have hm : 0 < m := by dsimp [m]; omega
    refine ⟨D * (2 * m), Nat.mul_pos hD (by omega), ?_⟩
    intro i hi hc
    simp only [Int.natCast_mul]
    change ∃ d : Int, 0 < d ∧ (D : Int) * (2 * (m : Int)) = 2 * ((c i).natAbs : Int) * d
    by_cases he : i = n
    · subst i
      have hne : (c n).natAbs ≠ 0 := fun h => hc (Int.natAbs_eq_zero.mp h)
      have h : m = (c n).natAbs := by dsimp [m]; omega
      rw [h]
      exact ⟨D, by omega, Int.mul_comm _ _⟩
    · obtain ⟨d, hd, hs⟩ := hperiod i (by omega) hc
      refine ⟨d * (2 * (m : Int)), Int.mul_pos hd (by omega), ?_⟩
      rw [hs]
      grind

theorem grid_exists (hc : Padded n c) : Nonempty (Grid c) := by
  classical
  obtain ⟨D, hD, h⟩ := common_periods c n
  have hex : ∀ i, ∃ d : Int, 0 < d ∧ (c i ≠ 0 → (D : Int) = 2 * ((c i).natAbs : Int) * d) := by
    intro i
    by_cases hz : c i = 0
    · exact ⟨1, by omega, fun hne => False.elim (hne hz)⟩
    · have hi : i < n := by
        by_cases hi : i < n
        · exact hi
        · exact False.elim (hz (hc i (.inr (by omega))))
      obtain ⟨d, hd, hs⟩ := h i hi hz
      exact ⟨d, hd, fun _ => hs⟩
  exact ⟨⟨D, hD, fun i => (hex i).choose, fun i => (hex i).choose_spec.1,
    fun i => (hex i).choose_spec.2⟩⟩

private def Grid.state (g : Grid c) (t : Nat) (pass : Bool) (cut : Nat) (i : Nat) : Int :=
  rounded pass cut i (g.period i) t (c i)

private theorem Grid.at_zero (g : Grid c) (pass cut) : g.state 0 pass cut = fun _ => 0 := by
  funext i
  simp [Grid.state, rounded, magnitude_zero _ (g.period_pos i)]

private theorem Grid.at_last (g : Grid c) (pass cut) : g.state g.last pass cut = c := by
  funext i
  by_cases h : c i = 0
  · simp [Grid.state, rounded, h]
  · simp only [Grid.state, rounded, g.scale i h, magnitude_end _ _ (g.period_pos i)]
    by_cases hp : 0 < c i
    · simp [hp, Int.natAbs_of_nonneg (by omega : 0 ≤ c i)]
    · have hn : c i < 0 := by omega
      have ha : ((c i).natAbs : Int) = -(c i) := by
        rw [← Int.natAbs_neg (c i), Int.natAbs_of_nonneg (by omega)]
      simp [hp, hn, ha]

private def OneBuffer (n : Nat) (x q : Nat → Int) : Prop :=
  ∀ j, j < n → -1 ≤ x j + curvature q j

private theorem Grid.safe (g : Grid c) (t : Nat) (pass cut) (ht : t ≤ g.last)
    (hx : ∀ j, j < n → 0 ≤ x j) (hy : ∀ j, j < n → 0 ≤ x j + curvature c j) :
    OneBuffer n x (g.state t pass cut) := by
  intro j hj
  by_cases h₀ : t = 0
  · subst t
    rw [g.at_zero]
    have := hx j hj
    simp [curvature]
    omega
  by_cases h₁ : t = g.last
  · subst t
    rw [g.at_last]
    have := hy j hj
    omega
  let D : Int := g.last
  let T : Int := t
  let y := x j + curvature c j
  let base := 2 * ((D - T) * x j + T * y)
  let e := fun i => 2 * (D * g.state t pass cut i - T * c i)
  have hT : 0 < T := by dsimp [T]; omega
  have hDT : 0 < D - T := by dsimp [D, T]; omega
  have hD : 0 < D := by omega
  have hx₀ := hx j hj
  have hy₀ : 0 ≤ y := hy j hj
  have ha := Int.mul_nonneg (Int.le_of_lt hDT) hx₀
  have hb := Int.mul_nonneg (Int.le_of_lt hT) hy₀
  have hbase : 0 ≤ base := by dsimp [base]; omega
  have hzero : base = 0 → curvature c j = 0 := by
    intro hz
    have hax : (D - T) * x j = 0 := by dsimp only [base] at hz; omega
    have hby : T * y = 0 := by dsimp only [base] at hz; omega
    have hxx : x j = 0 := (Int.mul_eq_zero.mp hax).resolve_left (by omega)
    have hyy : y = 0 := (Int.mul_eq_zero.mp hby).resolve_left (by omega)
    dsimp [y] at hyy
    omega
  have he (i : Nat) := rounded_bounds pass cut i D (g.period i) T (c i) hD (g.period_pos i) (g.scale i)
  have hrow : 2 * (D * (x j + curvature (g.state t pass cut) j)) =
        base + e j - 2 * e (j + 1) + e (j + 2) := by
    dsimp only [base, e, y, curvature]
    grind
  exact one_buffer_at_cut pass cut j D base _ (c j) (c (j + 1)) (c (j + 2)) _ _ _
    hD hbase (he j).1 (he (j + 1)).1 (he (j + 2)).1 hrow hzero
    (he j).2.1 (he (j + 1)).2.2 (he (j + 2)).2.1

private theorem Grid.same_elsewhere (g : Grid c) (t : Nat) (pass : Bool) {cut i : Nat}
    (h : i ≠ cut) : g.state t pass (cut + 1) i = g.state t pass cut i := by
  have he : i < cut + 1 ↔ i < cut := by omega
  simp only [Grid.state, rounded, advanced, he]

private theorem Grid.site_step (g : Grid c) (t : Nat) (pass : Bool) (i : Nat) :
    let p := g.state t pass i i
    let q := g.state t pass (i + 1) i
    q = p ∨ ((q = p + 1 ∨ q = p + (-1)) ∧ q.natAbs = p.natAbs + 1 ∧ c i ≠ 0) := by
  let d := g.period i
  let a := magnitude d t False
  let b := magnitude d t True
  have ha : 0 ≤ a := magnitude_nonneg d t (g.period_pos i) (by omega) False
  have hs : b = a ∨ b = a + 1 := magnitude_step d t (g.period_pos i)
  have hinc : b = a + 1 → b.natAbs = a.natAbs + 1 := by
    intro he
    have ha' := Int.natAbs_of_nonneg ha
    have hb' := Int.natAbs_of_nonneg (a := b) (by omega)
    omega
  have hlt : i < i + 1 := by omega
  by_cases hp : 0 < c i
  · cases pass
    · simp only [Grid.state, rounded, advanced, hp, hlt, Nat.lt_irrefl, ↓reduceIte, or_true, or_false,
        Bool.false_eq_true]
      exact hs.imp id (fun h => ⟨.inl h, hinc h, by omega⟩)
    · simp [Grid.state, rounded, advanced, hp]
  · by_cases hn : c i < 0
    · cases pass
      · simp [Grid.state, rounded, advanced, hp]
      · simp only [Grid.state, rounded, advanced, hp, hn, hlt, Nat.lt_irrefl, ↓reduceIte,
          and_true, and_false, Int.natAbs_neg]
        change -b = -a ∨ ((-b = -a + 1 ∨ -b = -a + -1) ∧ b.natAbs = a.natAbs + 1 ∧ c i ≠ 0)
        exact hs.imp (fun h => by omega) (fun h => ⟨.inr (by omega), hinc h, by omega⟩)
    · simp [Grid.state, rounded, hp, hn]

private theorem Grid.switch_pass (g : Grid c) (hc : Padded n c) (t : Nat) :
    g.state t false n = g.state t true 0 := by
  funext i
  by_cases hi : i < n
  · simp [Grid.state, rounded, advanced, hi]
  · simp [Grid.state, rounded, hc i (.inr (by omega))]

private theorem Grid.next_tick (g : Grid c) (hc : Padded n c) (t : Nat) :
    g.state t true n = g.state (t + 1) false 0 := by
  funext i
  by_cases hi : i < n
  · have he : magnitude (g.period i) t True = magnitude (g.period i) (↑(t + 1)) False := by
      unfold magnitude
      simp only [ite_true, ite_false, Int.sub_zero, Int.natCast_add]
      congr 1
      omega
    simp [Grid.state, rounded, advanced, hi, he]
  · simp [Grid.state, rounded, hc i (.inr (by omega))]

def Rising (allowed : (Nat → Int) → Prop) (n : Nat) (p q : Nat → Int) : Prop :=
  ∃ k, CoeffPath allowed n k p q ∧ mass p n + k = mass q n

theorem Rising.append (h₁ : Rising allowed n p q) (h₂ : Rising allowed n q r) :
    Rising allowed n p r := by
  obtain ⟨k, hp, hm⟩ := h₁
  obtain ⟨l, hq, hn⟩ := h₂
  exact ⟨k + l, hp.append hq, by omega⟩

private theorem Grid.pass_path (g : Grid c) (hc : Padded n c) (t : Nat) (pass : Bool)
    (allowed : (Nat → Int) → Prop) (hsafe : ∀ cut, allowed (g.state t pass cut)) :
    ∀ cut, cut ≤ n → Rising allowed n (g.state t pass 0) (g.state t pass cut) := by
  intro cut
  induction cut with
  | zero => exact fun _ => ⟨0, .refl (hsafe 0), rfl⟩
  | succ i ih =>
    intro hib
    refine (ih (by omega)).append ?_
    have heq (j) (hn : j ≠ i) := g.same_elsewhere t pass hn
    rcases g.site_step t pass i with hstay | ⟨hunit, hcount, hnz⟩
    · have hstate : g.state t pass (i + 1) = g.state t pass i := by
        funext j
        by_cases h : j = i
        · simpa [h] using hstay
        · exact heq j h
      rw [hstate]
      exact ⟨0, .refl (hsafe i), rfl⟩
    · let p := g.state t pass i
      let q := g.state t pass (i + 1)
      let s := q i - p i
      have hs : s = 1 ∨ s = -1 := by dsimp [s, p, q]; omega
      have hlo : 2 ≤ i := by
        by_cases h : i < 2
        · exact False.elim (hnz (hc i (.inl h)))
        · omega
      refine ⟨1, .step (hsafe i) hlo (by omega) hs ?_ (.refl (hsafe (i + 1))), ?_⟩
      · intro j
        by_cases h : j = i
        · subst j
          simp only [impulse, s]
          change q i = p i + (q i - p i)
          omega
        · simp [impulse, h, heq j h]
      · have hsum := mass_update (n := n) (p := q) (q := p) (site := i) (by omega) heq
        change (q i).natAbs = (p i).natAbs + 1 at hcount
        change mass p n + 1 = mass q n
        omega

private theorem Grid.tick_path (g : Grid c) (hc : Padded n c) (t : Nat)
    (allowed : (Nat → Int) → Prop) (hsafe : ∀ pass cut, allowed (g.state t pass cut)) :
    Rising allowed n (g.state t false 0) (g.state t true n) := by
  have h := g.pass_path hc t false allowed (hsafe false) n (Nat.le_refl n)
  rw [g.switch_pass hc t] at h
  exact h.append (g.pass_path hc t true allowed (hsafe true) n (Nat.le_refl n))

private theorem Grid.all_ticks (g : Grid c) (hc : Padded n c)
    (allowed : (Nat → Int) → Prop)
    (hsafe : ∀ t, t ≤ g.last → ∀ pass cut, allowed (g.state t pass cut)) :
    ∀ t, t ≤ g.last → Rising allowed n (g.state 0 false 0) (g.state t false 0) := by
  intro t
  induction t with
  | zero => exact fun _ => ⟨0, .refl (hsafe 0 (by omega) false 0), rfl⟩
  | succ t ih =>
    intro ht
    have h := g.tick_path hc t allowed (hsafe t (by omega))
    rw [g.next_tick hc t] at h
    exact (ih (by omega)).append h

/-- For nonnegative endpoints, the padded displacement admits a shortest unit schedule
with every unbuffered intermediate entry at least `-1`. -/
theorem one_buffer_schedule {x : Nat → Int} (hc : Padded n c)
    (hx : ∀ j, j < n → 0 ≤ x j) (hy : ∀ j, j < n → 0 ≤ x j + curvature c j) :
    CoeffPath (fun q => ∀ j, j < n → -1 ≤ x j + curvature q j) n (mass c n) (fun _ => 0) c := by
  obtain ⟨g⟩ := grid_exists hc
  have h := g.all_ticks hc (OneBuffer n x) (fun t ht pass cut => g.safe t pass cut ht hx hy)
    g.last (Nat.le_refl _)
  rw [g.at_zero, g.at_last] at h
  obtain ⟨k, hp, hk⟩ := h
  have he : k = mass c n := by simpa using hk
  change CoeffPath (OneBuffer n x) n (mass c n) (fun _ => 0) c
  simpa [he] using hp

end LeanProofs.TripleMoves
