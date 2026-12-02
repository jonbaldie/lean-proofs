import Matching
import Recovery

/-! The marked gap coordinates describe the actual cyclic gaps of the unit circle. -/

namespace ErasedKnot
namespace Circle

open Set
open scoped Classical

/-- Project the successive partial sums onto the unit additive circle. -/
noncomputable def circleSitesFrom (xs : List ℝ) : Finset UnitAddCircle :=
  (sitesFrom 0 xs).toFinset.image (fun x : ℝ => (x : UnitAddCircle))

noncomputable def circleSites (s : State) : Finset UnitAddCircle := circleSitesFrom (gaps s)

private theorem mem_lifts_circleSitesFrom {xs : List ℝ} {x : ℝ} :
    x ∈ lifts (circleSitesFrom xs) ↔
      ∃ y ∈ sitesFrom 0 xs, (y : UnitAddCircle) = x := by
  simp [lifts, circleSitesFrom, Finset.mem_image]

private theorem coe_injective_on_unit :
    Set.InjOn (fun x : ℝ => (x : UnitAddCircle)) (Ico 0 1) := by
  intro x hx y hy h
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ))
    (a := 0) (by simpa using hx) (by simpa using hy)).mp h

private theorem sites_from_zero_range {xs : List ℝ} (hp : ∀ g ∈ xs, 0 < g)
    (hs : xs.sum = 1) {y : ℝ} (hy : y ∈ sitesFrom 0 xs) : y ∈ Ico 0 1 := by
  simpa [hs] using sitesFrom_range hp hy

private theorem coe_add_integer (x : ℝ) (n : ℤ) : ((x + n : ℝ) : UnitAddCircle) = x := by
  change (QuotientAddGroup.mk (x + (n : ℝ)) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk x
  rw [QuotientAddGroup.eq_iff_sub_mem]
  change x + (n : ℝ) - x ∈ AddSubgroup.zmultiples (1 : ℝ)
  rw [add_sub_cancel_left]
  exact ⟨n, by simp [zsmul_eq_mul]⟩

private theorem eq_add_integer_of_coe_eq {x y : ℝ} (h : (x : UnitAddCircle) = y) :
    ∃ n : ℤ, x = y + n := by
  change (QuotientAddGroup.mk x : AddCircle (1 : ℝ)) = QuotientAddGroup.mk y at h
  rw [QuotientAddGroup.eq_iff_sub_mem] at h
  obtain ⟨n, hn⟩ := h
  simp only [zsmul_eq_mul, mul_one] at hn
  exact ⟨n, by linarith⟩

private theorem gap_add_integer {S : Finset UnitAddCircle} {a b : ℝ} (hg : CyclicGap S a b)
    (n : ℤ) : CyclicGap S (a + n) (b + n) := by
  obtain ⟨hab, ha, hb, hclear⟩ := hg
  have hmem (z : ℝ) : z + (n : ℝ) ∈ lifts S ↔ z ∈ lifts S := by
    change ((z + n : ℝ) : UnitAddCircle) ∈ S ↔ (z : UnitAddCircle) ∈ S
    rw [coe_add_integer]
  refine ⟨by linarith, (hmem a).mpr ha, (hmem b).mpr hb, ?_⟩
  rintro z ⟨haz, hzb⟩ hz
  apply hclear (z - n) ⟨by linarith, by linarith⟩
  exact (hmem (z - n)).mp (by simpa using hz)

/-- A gap at any list cut is an actual cyclic gap, including the last gap ending at 1. -/
theorem cyclicGap_at_cut {xs : List ℝ} (hp : ∀ g ∈ xs, 0 < g) (hs : xs.sum = 1)
    {p q : List ℝ} {g : ℝ} (hx : xs = p ++ g :: q) :
    CyclicGap (circleSitesFrom xs) p.sum (p.sum + g) := by
  subst xs
  have hg := hp g (by simp)
  have hp' (y) (hy : y ∈ p) := hp y (List.mem_append_left _ hy)
  have hq (y) (hy : y ∈ q) := hp y (List.mem_append_right _ (List.mem_cons_of_mem _ hy))
  have ha₀ : 0 ≤ p.sum := List.sum_nonneg fun y hy => (hp' y hy).le
  have hb₁ : p.sum + g ≤ 1 := by
    have hq₀ : 0 ≤ q.sum := List.sum_nonneg fun y hy => (hq y hy).le
    simp only [List.sum_append, List.sum_cons] at hs
    linarith
  have hcoords : sitesFrom 0 (p ++ g :: q) =
      sitesFrom 0 p ++ p.sum :: sitesFrom (p.sum + g) q := by
    rw [sitesFrom_append, zero_add, sitesFrom]
  refine ⟨lt_add_of_pos_right _ hg, ?_, ?_, ?_⟩
  · exact mem_lifts_circleSitesFrom.mpr ⟨p.sum, by simp [hcoords], rfl⟩
  · apply mem_lifts_circleSitesFrom.mpr
    cases q with
    | nil =>
      have hb : p.sum + g = 1 := by simpa using hs
      obtain ⟨f, tail, hne⟩ : ∃ f tail, p ++ [g] = f :: tail :=
        List.exists_cons_of_ne_nil (by simp)
      refine ⟨0, by rw [hne]; simp [sitesFrom], ?_⟩
      rw [hb]
      simpa using (AddCircle.coe_add_period (1 : ℝ) 0).symm
    | cons f tail => exact ⟨p.sum + g, by simp [hcoords, sitesFrom], rfl⟩
  · rintro z ⟨haz, hzb⟩ hz
    obtain ⟨y, hy, hyz⟩ := mem_lifts_circleSitesFrom.mp hz
    have hz' : z ∈ Ico (0 : ℝ) 1 := ⟨ha₀.trans haz.le, hzb.trans_le hb₁⟩
    have he := coe_injective_on_unit (sites_from_zero_range hp hs hy) hz' hyz
    subst y
    rw [hcoords, List.mem_append, List.mem_cons] at hy
    rcases hy with hy | rfl | hy
    · exact haz.not_ge (by simpa using (sitesFrom_range hp' hy).2.le)
    · exact (lt_irrefl _ haz)
    · exact hzb.not_ge (sitesFrom_range hq hy).1

private theorem consecutive_at_cut {xs : List ℝ} (hp : ∀ g ∈ xs, 0 < g) (hs : xs.sum = 1)
    {p q : List ℝ} {g h : ℝ} (hx : xs = p ++ g :: h :: q) :
    CyclicGap (circleSitesFrom xs) p.sum (p.sum + g) ∧
      CyclicGap (circleSitesFrom xs) (p.sum + g) (p.sum + g + h) := by
  refine ⟨cyclicGap_at_cut hp hs hx, ?_⟩
  have hx' : xs = (p ++ [g]) ++ h :: q := by simpa [List.append_assoc] using hx
  simpa using cyclicGap_at_cut hp hs hx'

private theorem consecutive_at_wrap {xs : List ℝ} (hp : ∀ g ∈ xs, 0 < g) (hs : xs.sum = 1)
    {p : List ℝ} {f l : ℝ} (hx : xs = f :: (p ++ [l])) :
    CyclicGap (circleSitesFrom xs) (f :: p).sum 1 ∧
      CyclicGap (circleSitesFrom xs) 1 (1 + f) := by
  have hx' : xs = (f :: p) ++ [l] := hx
  have hl : (f :: p).sum + l = 1 := by simpa [hx', List.sum_append, add_assoc] using hs
  have hlast := cyclicGap_at_cut hp hs hx'
  rw [hl] at hlast
  have hf := cyclicGap_at_cut hp hs (p := []) hx
  have hfirst := gap_add_integer hf 1
  exact ⟨hlast, by simpa [add_comm] using hfirst⟩

private theorem pairSpans_cases {xs : List ℝ} {d : ℝ} (hn : 2 ≤ xs.length)
    (hd : d ∈ pairSpans xs) :
    (∃ p q g h, xs = p ++ g :: h :: q ∧ d = g + h) ∨
      (∃ p f l, xs = f :: (p ++ [l]) ∧ d = l + f) := by
  have hchain (g : ℝ) (ys : List ℝ) (hy : d ∈ matchingChain g ys) :
      ∃ p q u v, g :: ys = p ++ u :: v :: q ∧ d = u + v := by
    induction ys generalizing g with
    | nil =>
      change d ∈ (0 : Multiset ℝ) at hy
      simp at hy
    | cons h ys ih =>
      change d ∈ ({g + h} : Multiset ℝ) + matchingChain h ys at hy
      simp only [Multiset.mem_add, Multiset.mem_singleton] at hy
      rcases hy with hd | ht
      · exact ⟨[], ys, g, h, rfl, hd⟩
      · obtain ⟨p, q, u, v, he, hd⟩ := ih h ht
        exact ⟨g :: p, q, u, v, congrArg (g :: ·) he, hd⟩
  have hlast (g l : ℝ) (ys : List ℝ) : matchingLast g (ys ++ [l]) = l := by
    induction ys generalizing g with
    | nil => rfl
    | cons y ys ih => exact ih y
  cases xs with
  | nil => simp at hn
  | cons f xs =>
    change d ∈ ({matchingLast f xs + f} : Multiset ℝ) + matchingChain f xs at hd
    simp only [Multiset.mem_add, Multiset.mem_singleton] at hd
    rcases hd with hd | hd
    · rcases List.eq_nil_or_concat xs with rfl | ⟨p, l, he⟩
      · simp at hn
      · rw [he, List.concat_eq_append, hlast] at hd
        exact Or.inr ⟨p, f, l, by rw [he, List.concat_eq_append], hd⟩
    · exact Or.inl (hchain f xs hd)

/-- Each list span is realized by two consecutive geometric gaps on the unit circle. -/
theorem pairSpans_subset_twoGapLengths {xs : List ℝ} (hp : ∀ g ∈ xs, 0 < g)
    (hs : xs.sum = 1) (hn : 2 ≤ xs.length) {d : ℝ} (hd : d ∈ pairSpans xs) :
    d ∈ TwoGapLengths (circleSitesFrom xs) := by
  rcases pairSpans_cases hn hd with ⟨p, q, g, h, he, rfl⟩ | ⟨p, f, l, he, rfl⟩
  · obtain ⟨h₁, h₂⟩ := consecutive_at_cut hp hs he
    exact ⟨_, _, _, h₁, h₂, by ring⟩
  · obtain ⟨h₁, h₂⟩ := consecutive_at_wrap hp hs he
    have hl : (f :: p).sum + l = 1 := by simpa [he, List.sum_append, add_assoc] using hs
    exact ⟨_, _, _, h₁, h₂, by linarith⟩

/-- The same bridge stated for a valid marked state. -/
theorem pairSpan_mem_twoGapLengths {s : State} (hv : Valid s) (hn : 2 ≤ (gaps s).length)
    {d : ℝ} (hd : d ∈ pairSpans (gaps s)) : d ∈ TwoGapLengths (circleSites s) :=
  pairSpans_subset_twoGapLengths (fun _ hg => gaps_pos hv hg) hv.2 hn hd

private theorem exists_cut_of_mem_sitesFrom {xs : List ℝ} {x a : ℝ} (ha : a ∈ sitesFrom x xs) :
    ∃ p g q, xs = p ++ g :: q ∧ a = x + p.sum := by
  induction xs generalizing x with
  | nil => simp [sitesFrom] at ha
  | cons g gs ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨[], g, gs, rfl, by simp⟩
    · obtain ⟨p, h, q, he, ha⟩ := ih ha
      exact ⟨g :: p, h, q, congrArg (g :: ·) he, by simpa [add_assoc] using ha⟩

private theorem cyclicGap_right_unique {S : Finset UnitAddCircle} {a b c : ℝ}
    (hb : CyclicGap S a b) (hc : CyclicGap S a c) : b = c := by
  apply le_antisymm
  · exact le_of_not_gt fun h => hb.2.2.2 c ⟨hc.1, h⟩ hc.2.2.1
  · exact le_of_not_gt fun h => hc.2.2.2 b ⟨hb.1, h⟩ hb.2.2.1

/-- The geometric span lengths are exactly the support of the list multiset. -/
theorem twoGapLengths_eq_pairSpans {xs : List ℝ} (hp : ∀ g ∈ xs, 0 < g)
    (hs : xs.sum = 1) (hn : 2 ≤ xs.length) :
    TwoGapLengths (circleSitesFrom xs) = {d | d ∈ pairSpans xs} := by
  ext d
  refine ⟨?_, pairSpans_subset_twoGapLengths hp hs hn⟩
  rintro ⟨a, c, b, h₁, h₂, rfl⟩
  obtain ⟨a₀, ha₀, hae⟩ := mem_lifts_circleSitesFrom.mp h₁.2.1
  obtain ⟨n, ha⟩ := eq_add_integer_of_coe_eq hae.symm
  obtain ⟨p, g, q, he, ha₀e⟩ := exists_cut_of_mem_sitesFrom ha₀
  rw [ha₀e, zero_add] at ha
  have hlength {u v : ℝ} (hu : CyclicGap (circleSitesFrom xs) p.sum u)
      (hv : CyclicGap (circleSitesFrom xs) u v) : b - a = v - p.sum := by
    have hc : c = u + (n : ℝ) := cyclicGap_right_unique (by simpa only [ha] using h₁)
      (gap_add_integer hu n)
    have hb : b = v + (n : ℝ) := cyclicGap_right_unique (by simpa only [hc] using h₂)
      (gap_add_integer hv n)
    rw [ha, hb]
    ring
  change b - a ∈ pairSpans xs
  cases q with
  | cons h q =>
    obtain ⟨hu, hv⟩ := consecutive_at_cut hp hs he
    rw [hlength hu hv, show p.sum + g + h - p.sum = g + h by ring, he]
    exact adjacent_mem_pairSpans p q g h
  | nil =>
    have hne : p ≠ [] := by
      intro h
      simp [he, h] at hn
    obtain ⟨f, p, rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨hu, hv⟩ := consecutive_at_wrap hp hs he
    have hsum : (f :: p).sum + g = 1 := by simpa [he, List.sum_append, add_assoc] using hs
    rw [hlength hu hv, show 1 + f - (f :: p).sum = g + f by linarith, he, pairSpans_rotate]
    exact adjacent_mem_pairSpans [] p g f

theorem circleSitesFrom_card {xs : List ℝ} (hp : ∀ g ∈ xs, 0 < g) (hs : xs.sum = 1) :
    (circleSitesFrom xs).card = xs.length := by
  unfold circleSitesFrom
  rw [Finset.card_image_iff.mpr, List.toFinset_card_of_nodup, sitesFrom_length]
  · exact (sitesFrom_increasing 0 hp).imp (fun h => ne_of_lt h)
  · intro x hx y hy h
    exact coe_injective_on_unit (sites_from_zero_range hp hs (by simpa using hx))
      (sites_from_zero_range hp hs (by simpa using hy)) h

@[simp] theorem circleSites_card {s : State} (hv : Valid s) :
    (circleSites s).card = (gaps s).length :=
  circleSitesFrom_card (fun _ hg => gaps_pos hv hg) hv.2

/-- The list maximum gives the exact known-erasure minimax error at a marked state. -/
theorem marked_adversarial_uniform_minimax {s : State} (hv : Valid s)
    (hn : 2 ≤ (gaps s).length) :
    IsLeast {r | ∃ A : ErasureRecovery (circleSites s), ErasureBound (circleSites s) A r}
      (largestPair (gaps s) / 2) := by
  apply adversarial_uniform_minimax _ (by rw [circleSites_card hv]; omega)
  rw [circleSites, twoGapLengths_eq_pairSpans (fun _ hg => gaps_pos hv hg) hv.2 hn]
  have hne : gaps s ≠ [] := by
    intro h
    simp [h] at hn
  exact ⟨largestPair_is_span hne, largestPair_cap _⟩

theorem zero_mem_circleSites {s : State} (hv : Valid s) : 0 ∈ circleSites s := by
  have hne : gaps s ≠ [] := by
    intro h
    simpa [h] using hv.2
  obtain ⟨g, gs, hg⟩ := List.exists_cons_of_ne_nil hne
  change (0 : UnitAddCircle) ∈ circleSitesFrom (gaps s)
  rw [← AddCircle.coe_zero (1 : ℝ)]
  exact mem_lifts_circleSitesFrom.mpr ⟨0, by simp [hg, sitesFrom], rfl⟩

/-- Insertion of a new circle point lifts to one marked transition. -/
theorem lift_circle_site_insertion {s : State} (hv : Valid s) {y : UnitAddCircle}
    (hy : y ∉ circleSites s) :
    ∃ t, MarkedStep s t ∧ Valid t ∧ circleSites t = insert y (circleSites s) := by
  let x := AddCircle.equivIco (1 : ℝ) 0 y
  have hxc : ((x : ℝ) : UnitAddCircle) = y := AddCircle.coe_equivIco
  have hxpos : 0 < (x : ℝ) := x.property.1.lt_of_ne fun h => hy (by
    rw [← hxc, ← h, AddCircle.coe_zero]
    exact zero_mem_circleSites hv)
  have hxlt : (x : ℝ) < 1 := by simpa using x.property.2
  have hxnew : (x : ℝ) ∉ sites s := by
    intro hx
    apply hy
    rw [← hxc]
    exact mem_lifts_circleSitesFrom.mpr ⟨x, hx, rfl⟩
  obtain ⟨t, front, back, hst, ht, hs, hcoords⟩ := lift_site_insertion hv hxpos hxlt hxnew
  refine ⟨t, hst, ht, ?_⟩
  change (sites t).toFinset.image _ = insert y ((sites s).toFinset.image _)
  rw [hs, hcoords]
  simp [List.toFinset_append, Finset.image_union, hxc, Finset.union_insert]

/-- The first `n + 1` sites, so index zero describes the singleton containing `f 0`. -/
noncomputable def prefixSites (f : ℕ → UnitAddCircle) (n : ℕ) : Finset UnitAddCircle :=
  (Finset.range (n + 1)).image f

private theorem prefixSites_succ (f : ℕ → UnitAddCircle) (n : ℕ) :
    prefixSites f (n + 1) = insert (f (n + 1)) (prefixSites f n) := by
  rw [prefixSites, Finset.range_add_one, Finset.image_insert]
  rfl

/-- Any injective insertion history starting at the origin has a coherent marked lift. -/
theorem lift_injective_sites {f : ℕ → UnitAddCircle} (hf : Function.Injective f) (h₀ : f 0 = 0) :
    ∃ s : ℕ → State, s 0 = initial ∧
      (∀ n, Valid (s n) ∧ circleSites (s n) = prefixSites f n) ∧
      ∀ n, MarkedStep (s n) (s (n + 1)) := by
  let Fiber (n : ℕ) := {s : State // Valid s ∧ circleSites s = prefixSites f n}
  have hinit : circleSites initial = prefixSites f 0 := by
    simp [circleSites, circleSitesFrom, sitesFrom, prefixSites, h₀]
  have hnext (n : ℕ) (s : Fiber n) : ∃ t : Fiber (n + 1), MarkedStep s.val t.val := by
    have hnew : f (n + 1) ∉ circleSites s.val := by
      rw [s.property.2]
      intro h
      obtain ⟨m, hm, he⟩ := Finset.mem_image.mp h
      exact (Finset.mem_range.mp hm).ne (hf he)
    obtain ⟨t, hst, ht, hsites⟩ := lift_circle_site_insertion s.property.1 hnew
    exact ⟨⟨t, ht, by rw [hsites, s.property.2, prefixSites_succ]⟩, hst⟩
  let run : (n : ℕ) → Fiber n := Nat.rec ⟨initial, initial_valid, hinit⟩
    (fun n s => (hnext n s).choose)
  exact ⟨fun n => (run n).val, rfl, fun n => (run n).property,
    fun n => (hnext n (run n)).choose_spec⟩

end Circle
end ErasedKnot
