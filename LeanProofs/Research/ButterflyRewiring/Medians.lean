import LeanProofs.Research.ButterflyRewiring.Geometry

namespace ButterflyRewiring

def signatures (d e : Nat) : List Triple := Id.run do
  return ((List.range (d + 1)).flatMap fun a =>
    (List.range (d - a + 1)).map fun b => (⟨a, b, d - a - b⟩ : Triple)).filter
      fun t => t.energy == e

theorem mem_signatures {d e : Nat} {t : Triple} : t ∈ signatures d e ↔ Spectral d e t := by
  cases t with
  | mk a b c =>
    simp [signatures, Spectral, Triple.total]
    intro _
    constructor
    · rintro ⟨_, ha, _, hb, rfl, rfl, hc⟩
      omega
    · intro total
      exact ⟨a, by omega, b, by omega, rfl, rfl, by omega⟩

def median (t : Triple) := max (min t.a t.b) (min (max t.a t.b) t.c)

theorem median_sorted {s : Triple} (hs : Sorted s) : median s = s.b := by
  obtain ⟨h₁, h₂⟩ := hs
  simp [median, Nat.min_eq_left h₁, Nat.max_eq_right h₁, Nat.min_eq_left h₂]

theorem median_act_sorted {s : Triple} (p : Order6) (hs : Sorted s) :
    median (p.act s) = s.b := by
  obtain ⟨h₁, h₂⟩ := hs
  cases p <;> simp only [Order6.act, median] <;> omega

private theorem median_le_step {d e : Nat} {s t : Triple}
    (hs : Spectral d e s) (ht : Spectral d e t) :
    2*(median t - median s) ≤ s.dist t := by
  have total := hs.1.trans ht.1.symm
  unfold Triple.total at total
  let k := s.dist t / 2
  have bound : t.a ≤ s.a + k ∧ t.b ≤ s.b + k ∧ t.c ≤ s.c + k := by
    dsimp [k, Triple.dist]
    omega
  obtain ⟨ha,hb,hc⟩ := bound
  have h : median t ≤ median s + k := by
    unfold median
    omega
  omega

theorem sorted_dist_le_permuted {d e : Nat} {s t : Triple} (ss : Sorted s) (st : Sorted t)
    (hs : Spectral d e s) (ht : Spectral d e t) (p r : Order6) :
    s.dist t ≤ (p.act s).dist (r.act t) := by
  have sp := (p.spectral_iff s).mpr hs
  have tp := (r.spectral_iff t).mpr ht
  cases Nat.le_total s.b t.b with
  | inl le =>
    have bound := median_le_step sp tp
    rwa [median_act_sorted r st, median_act_sorted p ss, ← sorted_dist ss st hs ht le] at bound
  | inr le =>
    have bound := median_le_step tp sp
    rw [median_act_sorted r st, median_act_sorted p ss, ← sorted_dist st ss ht hs le] at bound
    unfold Triple.dist at bound ⊢
    omega

def occupied (d e : Nat) : List Triple :=
  (signatures d e).filter fun t => decide (t.a ≤ t.b ∧ t.b ≤ t.c)

theorem mem_occupied {d e : Nat} {t : Triple} :
    t ∈ occupied d e ↔ Spectral d e t ∧ Sorted t := by
  simp [occupied, mem_signatures, Sorted]

private def gaps (d e : Nat) : List Nat :=
  let vs := occupied d e
  vs.flatMap fun s => (vs.filter (fun t => s.b < t.b &&
    vs.all (fun z => !(s.b < z.b && z.b < t.b)))).map (fun t => t.b - s.b)

/-- Largest gap between consecutive occupied medians. -/
def medianGap (d e : Nat) : Nat := (gaps d e).foldr max 0

def Consecutive (d e : Nat) (s t : Triple) :=
  s.b < t.b ∧ ∀ z, Spectral d e z → Sorted z → s.b < z.b → z.b < t.b → False

private theorem mem_gaps {d e n : Nat} :
    n ∈ gaps d e ↔ ∃ s t, Spectral d e s ∧ Sorted s ∧ Spectral d e t ∧ Sorted t ∧
      Consecutive d e s t ∧ t.b - s.b = n := by
  simp only [gaps, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true,
    List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq,
    decide_eq_false_iff_not, mem_occupied, Consecutive]
  grind

private theorem twice_max_le (xs : List Nat) (q : Nat) :
    2*xs.foldr max 0 ≤ q ↔ ∀ n ∈ xs, 2*n ≤ q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp, ← ih]
    omega

theorem consecutive_gap_le_of_path {d e q : Nat} {a b s t : Triple}
    (gap : Consecutive d e a b) (hs : Spectral d e s)
    (left : median s ≤ a.b) (right : b.b ≤ median t)
    (path : Path (fun x z => Spectral d e z ∧ x.dist z ≤ q) s t) :
    2*(b.b-a.b) ≤ q := by
  obtain ⟨lt, consecutive⟩ := gap
  apply Nat.le_of_not_lt
  intro small
  have invariant {y : Triple} (p : Path (fun x z => Spectral d e z ∧ x.dist z ≤ q) s y) :
      Spectral d e y ∧ median y ≤ a.b := by
    induction p with
    | refl => exact ⟨hs, left⟩
    | @tail x y _ edge ih =>
      refine ⟨edge.1, ?_⟩
      obtain ⟨hx, below⟩ := ih
      have step := median_le_step hx edge.1
      have cost := edge.2
      obtain ⟨z, sz, ord, eq⟩ := sorted_rep y
      have hz : Spectral d e z := (ord.spectral_iff z).mp (eq ▸ edge.1)
      have med : median y = z.b := eq ▸ median_act_sorted ord sz
      apply Nat.le_of_not_lt
      intro above
      apply consecutive z hz sz <;> omega
  have endpt := (invariant path).2
  omega

theorem medianGap_le_of_connected {d e q : Nat} (hc : QuotConnected d e q) :
    2*medianGap d e ≤ q := by
  apply (twice_max_le _ _).mpr
  intro n hn
  obtain ⟨s,t,hs,ss,ht,st,gap,rfl⟩ := mem_gaps.mp hn
  exact consecutive_gap_le_of_path gap hs (by rw [median_sorted ss]; omega)
    (by rw [median_sorted st]; omega) (hc s t hs ht)

abbrev SortedPath (d e q : Nat) (s t : Triple) :=
  Path (fun x y => Spectral d e y ∧ Sorted y ∧ x.dist y ≤ q) s t

theorem sorted_path_between {d e q : Nat} {s t : Triple}
    (within : ∀ a b, Spectral d e a → Sorted a → Spectral d e b → Sorted b →
      s.b ≤ a.b → b.b ≤ t.b → Consecutive d e a b → 2*(b.b-a.b) ≤ q)
    (hs : Spectral d e s) (ht : Spectral d e t) (ss : Sorted s) (st : Sorted t)
    (le : s.b ≤ t.b) : SortedPath d e q s t ∧ SortedPath d e q t s := by
  classical
  by_cases middle : ∃ z, Spectral d e z ∧ Sorted z ∧ s.b < z.b ∧ z.b < t.b
  · obtain ⟨z, hz, sz, l, r⟩ := middle
    obtain ⟨f₁,b₁⟩ := sorted_path_between
      (fun a b h₁ h₂ h₃ h₄ l₁ r₁ => within a b h₁ h₂ h₃ h₄ l₁ (by omega))
      hs hz ss sz (by omega)
    obtain ⟨f₂,b₂⟩ := sorted_path_between
      (fun a b h₁ h₂ h₃ h₄ l₁ r₁ => within a b h₁ h₂ h₃ h₄ (by omega) r₁)
      hz ht sz st (by omega)
    exact ⟨f₁.trans f₂, b₂.trans b₁⟩
  · have bound : 2 * (t.b - s.b) ≤ q := by
      by_cases eq : t.b = s.b
      · simp [eq]
      · exact within s t hs ss ht st (Nat.le_refl _) (Nat.le_refl _)
          ⟨by omega, fun z w o l r => middle ⟨z,w,o,l,r⟩⟩
    have f := sorted_dist ss st hs ht le
    have b : t.dist s = s.dist t := by unfold Triple.dist; omega
    exact ⟨.tail (.refl _) ⟨ht, st, f ▸ bound⟩, .tail (.refl _) ⟨hs, ss, by omega⟩⟩
termination_by t.b - s.b
decreasing_by all_goals omega

private theorem sorted_route_of_gap {d e q : Nat} {s t : Triple} (hgap : 2*medianGap d e ≤ q)
    (hs : Spectral d e s) (ht : Spectral d e t) (ss : Sorted s) (st : Sorted t) :
    SortedPath d e q s t := by
  have adjacent (a b : Triple) (h₁ : Spectral d e a) (h₂ : Sorted a)
      (h₃ : Spectral d e b) (h₄ : Sorted b) (con : Consecutive d e a b) :
      2*(b.b-a.b) ≤ q :=
    (twice_max_le _ _).mp hgap _ (mem_gaps.mpr ⟨a,b,h₁,h₂,h₃,h₄,con,rfl⟩)
  have within {a b : Triple} := fun x y h₁ h₂ h₃ h₄ (_ : a.b ≤ x.b) (_ : y.b ≤ b.b) =>
    adjacent x y h₁ h₂ h₃ h₄
  cases Nat.le_total s.b t.b with
  | inl le => exact (sorted_path_between within hs ht ss st le).1
  | inr le => exact (sorted_path_between within ht hs st ss le).2

theorem sorted_path_of_gap {d e q : Nat} {s t : Triple} (hgap : 2*medianGap d e ≤ q)
    (hs : Spectral d e s) (ht : Spectral d e t) (ss : Sorted s) (st : Sorted t) :
    Path (fun x y => Spectral d e y ∧ x.dist y ≤ q) s t :=
  (sorted_route_of_gap hgap hs ht ss st).map fun e => ⟨e.1,e.2.2⟩

theorem sorted_connected_iff_gap (d e q : Nat) :
    (∀ s t, Spectral d e s → Spectral d e t → Sorted s → Sorted t → SortedPath d e q s t) ↔
      2*medianGap d e ≤ q := by
  constructor
  · intro hc
    apply (twice_max_le _ _).mpr
    intro n hn
    obtain ⟨s,t,hs,ss,ht,st,gap,rfl⟩ := mem_gaps.mp hn
    exact consecutive_gap_le_of_path gap hs (by rw [median_sorted ss]; omega)
      (by rw [median_sorted st]; omega) ((hc s t hs ht ss st).map fun e => ⟨e.1,e.2.2⟩)
  · intro gap s t hs ht ss st
    exact sorted_route_of_gap gap hs ht ss st

end ButterflyRewiring
