import LeanProofs.Research.NetworkLeastAction.CrossStock

namespace LeanProofs.Research.NetworkLeastAction

variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
def regularActive (probe : V) (localActive : V → Int → Prop) (v : V) (x : Int) : Prop :=
  v ≠ probe ∧ localActive v x

omit [DecidableEq V] in
def TestsHold (tests : List (V × Int)) (s : Stock V) : Prop :=
  ∀ u t, (u, t) ∈ tests → t ≤ s u

def conjunctiveActive (probe : V) (localActive : V → Int → Prop)
    (tests : List (V × Int)) (v : V) (s : Stock V) : Prop :=
  if v = probe then TestsHold tests s else localActive v (s v)

section FirstProbe

variable {e : V → V → Int} {probe : V} {localActive : V → Int → Prop}
  {tests : List (V × Int)}

private theorem regular_to_stockLegal {s : Stock V} {w : List V}
    (legal : Legal e (regularActive probe localActive) s w) :
    StockLegal e (conjunctiveActive probe localActive tests) s w := by
  induction w generalizing s with
  | nil => trivial
  | cons v w ih =>
    exact ⟨by simpa [conjunctiveActive, legal.1.1] using legal.1.2, ih legal.2⟩

private theorem regular_of_no_test_prefix {s : Stock V} {w : List V}
    (noPrefix : ¬ ∃ a, Legal e (regularActive probe localActive) s a ∧
      TestsHold tests (run e s a))
    (legal : StockLegal e (conjunctiveActive probe localActive tests) s w) :
    Legal e (regularActive probe localActive) s w := by
  induction w generalizing s with
  | nil => trivial
  | cons v w ih =>
    by_cases hv : v = probe
    · exact (noPrefix ⟨[], trivial, by simpa [conjunctiveActive, hv, run] using legal.1⟩).elim
    · have enabled : regularActive probe localActive v (s v) :=
        ⟨hv, by simpa [conjunctiveActive, hv] using legal.1⟩
      refine ⟨enabled, ih ?_ legal.2⟩
      rintro ⟨a, ha, ht⟩
      exact noPrefix ⟨v :: a, ⟨enabled, ha⟩, ht⟩

theorem bounds_iff_no_regular_test_prefix (e : V → V → Int) (probe : V)
    (localActive : V → Int → Prop) (tests : List (V × Int))
    (off : ∀ v u, v ≠ u → 0 ≤ e v u)
    (mono : ∀ v {x y}, x ≤ y → localActive v x → localActive v y)
    (s : Stock V) (budget : List V) (absent : probe ∉ budget)
    (stable : Stable (regularActive probe localActive) (run e s budget)) :
    Bounds e (conjunctiveActive probe localActive tests) s budget ↔
      ¬ ∃ w, Legal e (regularActive probe localActive) s w ∧ TestsHold tests (run e s w) := by
  constructor
  · intro bounds
    rintro ⟨w, legal, passed⟩
    have extended : StockLegal e (conjunctiveActive probe localActive tests) s (w ++ [probe]) :=
      (stockLegal_append _ _ _ _ _).mpr
        ⟨regular_to_stockLegal legal, ⟨by simpa [conjunctiveActive] using passed, trivial⟩⟩
    have h := bounds (w ++ [probe]) extended probe
    simp [List.count_eq_zero.mpr absent] at h
  · intro noPrefix w legal
    apply least_action e (regularActive probe localActive) off ?_ s w budget
      (regular_of_no_test_prefix noPrefix legal) stable
    intro v x y h hx
    exact ⟨hx.1, mono v h hx.2⟩

end FirstProbe

private theorem countsLE_cons_iff {v : V} {w cap : List V} (mem : v ∈ cap) :
    CountsLE (v :: w) cap ↔ CountsLE w (cap.erase v) := by
  constructor <;> intro h u <;>
    have hc := (List.perm_cons_erase mem).count_eq u <;>
    specialize h u <;> simp only [List.count_cons] at hc h ⊢ <;> omega

private theorem exists_legal_saturated (e : V → V → Int) (active : V → Int → Prop)
    (s : Stock V) (cap : List V) :
    ∃ w, Legal e active s w ∧ CountsLE w cap ∧
      ∀ v, w.count v < cap.count v → ¬ active v (run e s w v) := by
  classical
  by_cases enabled : ∃ v, v ∈ cap ∧ active v (s v)
  · obtain ⟨v, mem, hv⟩ := enabled
    obtain ⟨w, legal, under, saturated⟩ := exists_legal_saturated e active (fire e s v)
      (cap.erase v)
    refine ⟨v :: w, ⟨hv, legal⟩, (countsLE_cons_iff mem).mpr under, ?_⟩
    intro u hu
    have hc := (List.perm_cons_erase mem).count_eq u
    simp only [List.count_cons] at hc hu
    exact saturated u (by omega)
  · refine ⟨[], trivial, fun u => by simp, ?_⟩
    intro u hu huActive
    exact enabled ⟨u, List.count_pos_iff.mp (by simpa using hu), huActive⟩
termination_by cap.length
decreasing_by
  rw [List.length_erase_of_mem mem]
  have := List.length_pos_of_mem mem
  omega

private theorem capped_historyLegal {e : V → V → Int} {active : V → Int → Prop} {cap : List V}
    {s : Stock V} {h : History V} {w : List V} (legal : Legal e active s w)
    (under : ∀ v, advance h w v ≤ cap.count v) :
    HistoryLegal e (fun v k _ x => k < cap.count v ∧ active v x) s h w := by
  induction w generalizing s h with
  | nil => trivial
  | cons v w ih =>
    refine ⟨⟨?_, legal.1⟩, ih legal.2 ?_⟩
    · have hv := under v
      simp [advance] at hv
      omega
    · intro u
      have hu := under u
      simp only [advance, List.count_cons, List.count_nil, Nat.zero_add] at hu ⊢
      omega

theorem capped_saturation_dominates (e : V → V → Int) (active : V → Int → Prop)
    (off : ∀ v u, v ≠ u → 0 ≤ e v u)
    (mono : ∀ v {x y}, x ≤ y → active v x → active v y)
    (s : Stock V) (cap w : List V)
    (saturated : ∀ v, w.count v < cap.count v → ¬ active v (run e s w v))
    (a : List V) (legal : Legal e active s a) (under : CountsLE a cap) : CountsLE a w := by
  refine history_least_action e (fun v k _ x => k < cap.count v ∧ active v x) off
    ?_ s (fun _ => 0) a w ?_ ?_
  · intro v k h h' x y _ hxy hx
    exact ⟨hx.1, mono v hxy hx.2⟩
  · exact capped_historyLegal (cap := cap) (h := fun _ => 0) legal
      (fun v => by simpa [advance] using under v)
  · intro v hv
    exact saturated v (by simpa [advance] using hv.1) hv.2

theorem exists_capped_saturation (e : V → V → Int) (active : V → Int → Prop)
    (off : ∀ v u, v ≠ u → 0 ≤ e v u)
    (mono : ∀ v {x y}, x ≤ y → active v x → active v y)
    (s : Stock V) (cap : List V) :
    ∃ w, Legal e active s w ∧ CountsLE w cap ∧
      (∀ v, w.count v < cap.count v → ¬ active v (run e s w v)) ∧
      ∀ a, Legal e active s a → CountsLE a cap → CountsLE a w := by
  obtain ⟨w, legal, under, saturated⟩ := exists_legal_saturated e active s cap
  exact ⟨w, legal, under, saturated, capped_saturation_dominates e active off mono s cap w saturated⟩

private theorem exists_append_perm_of_countsLE {a w : List V} (under : CountsLE a w) :
    ∃ rest, (a ++ rest).Perm w := by
  induction a generalizing w with
  | nil => exact ⟨w, List.Perm.refl w⟩
  | cons v a ih =>
    have mem : v ∈ w := List.count_pos_iff.mp (by
      have h := under v
      rw [List.count_cons_self] at h
      omega)
    obtain ⟨rest, perm⟩ := ih ((countsLE_cons_iff mem).mp under)
    exact ⟨rest, (perm.cons v).trans (List.perm_cons_erase mem).symm⟩

theorem countsLE_length {a w : List V} (under : CountsLE a w) : a.length ≤ w.length := by
  obtain ⟨rest, perm⟩ := exists_append_perm_of_countsLE under
  have h := perm.length_eq
  simp only [List.length_append] at h
  omega

theorem run_le_of_countsLE_of_count_eq (e : V → V → Int)
    (off : ∀ v u, v ≠ u → 0 ≤ e v u) (s : Stock V) {a w : List V} {u : V}
    (under : CountsLE a w) (own : a.count u = w.count u) :
    run e s a u ≤ run e s w u := by
  obtain ⟨rest, perm⟩ := exists_append_perm_of_countsLE under
  have h := perm.count_eq u
  simp only [List.count_append] at h
  have absent : u ∉ rest := List.count_eq_zero.mp (by omega)
  calc
    run e s a u ≤ run e (run e s a) rest u := absent_nondecreasing e off (run e s a) rest u absent
    _ = run e s w u := by rw [← run_append, run_perm e s perm]

theorem short_test_cap_decrement (e : V → V → Int) (off : ∀ v u, v ≠ u → 0 ≤ e v u)
    (s : Stock V) {a w : List V} {u : V} {t : Int} (under : CountsLE a w)
    (short : run e s w u < t) (passed : t ≤ run e s a u) :
    0 < w.count u ∧ CountsLE a (w.erase u) := by
  have lt : a.count u < w.count u := by
    by_cases h : a.count u < w.count u
    · exact h
    · have own := Nat.le_antisymm (under u) (Nat.le_of_not_gt h)
      have stocks := run_le_of_countsLE_of_count_eq e off s under own
      omega
  refine ⟨by omega, ?_⟩
  intro v
  by_cases hv : v = u
  · subst v
    rw [List.count_erase_self]
    omega
  · simpa only [List.count_erase_of_ne hv] using under v

def CappedFeasible (e : V → V → Int) (active : V → Int → Prop) (tests : List (V × Int))
    (s : Stock V) (cap : List V) : Prop :=
  ∃ w, Legal e active s w ∧ CountsLE w cap ∧ TestsHold tests (run e s w)

theorem bounds_iff_not_capped_feasible (e : V → V → Int) (probe : V)
    (localActive : V → Int → Prop) (tests : List (V × Int))
    (off : ∀ v u, v ≠ u → 0 ≤ e v u)
    (mono : ∀ v {x y}, x ≤ y → localActive v x → localActive v y)
    (s : Stock V) (budget : List V) (absent : probe ∉ budget)
    (stable : Stable (regularActive probe localActive) (run e s budget)) :
    Bounds e (conjunctiveActive probe localActive tests) s budget ↔
      ¬ CappedFeasible e (regularActive probe localActive) tests s budget := by
  rw [bounds_iff_no_regular_test_prefix e probe localActive tests off mono s budget absent stable]
  constructor
  · intro none
    rintro ⟨w, legal, _, passed⟩
    exact none ⟨w, legal, passed⟩
  · intro none
    rintro ⟨w, legal, passed⟩
    refine none ⟨w, legal, least_action e (regularActive probe localActive) off ?_
      s w budget legal stable, passed⟩
    intro v x y h hx
    exact ⟨hx.1, mono v h hx.2⟩

section Decrement

variable {e : V → V → Int} {active : V → Int → Prop} {tests : List (V × Int)}
  {s : Stock V} {w cap : List V} {u : V} {t : Int}

theorem not_capped_feasible_of_test_short_zero (off : ∀ v u, v ≠ u → 0 ≤ e v u)
    (dominates : ∀ a, Legal e active s a → CountsLE a cap → CountsLE a w)
    (test : (u, t) ∈ tests) (short : run e s w u < t) (zero : w.count u = 0) :
    ¬ CappedFeasible e active tests s cap := by
  rintro ⟨a, legal, under, passed⟩
  have positive := (short_test_cap_decrement e off s (dominates a legal under) short
    (passed u t test)).1
  omega

theorem capped_feasible_iff_erase_of_test_short (off : ∀ v u, v ≠ u → 0 ≤ e v u)
    (within : CountsLE w cap)
    (dominates : ∀ a, Legal e active s a → CountsLE a cap → CountsLE a w)
    (test : (u, t) ∈ tests) (short : run e s w u < t) :
    CappedFeasible e active tests s cap ↔ CappedFeasible e active tests s (w.erase u) := by
  constructor
  · rintro ⟨a, legal, under, passed⟩
    exact ⟨a, legal, (short_test_cap_decrement e off s (dominates a legal under) short
      (passed u t test)).2, passed⟩
  · rintro ⟨a, legal, under, passed⟩
    exact ⟨a, legal, fun v =>
      Nat.le_trans (under v) (Nat.le_trans (List.erase_sublist.count_le v) (within v)), passed⟩

theorem cap_erase_length_lt (within : CountsLE w cap) (positive : 0 < w.count u) :
    (w.erase u).length < cap.length := by
  have hlen := countsLE_length within
  have mem := List.count_pos_iff.mp positive
  have := List.length_pos_of_mem mem
  rw [List.length_erase_of_mem mem]
  omega

end Decrement

theorem exists_greatest_capped_test_prefix (e : V → V → Int) (active : V → Int → Prop)
    (tests : List (V × Int)) (off : ∀ v u, v ≠ u → 0 ≤ e v u)
    (mono : ∀ v {x y}, x ≤ y → active v x → active v y)
    (s : Stock V) (cap : List V) (feasible : CappedFeasible e active tests s cap) :
    ∃ w, Legal e active s w ∧ CountsLE w cap ∧ TestsHold tests (run e s w) ∧
      ∀ a, Legal e active s a → CountsLE a cap → TestsHold tests (run e s a) → CountsLE a w := by
  classical
  obtain ⟨g, legal, within, _, dominates⟩ := exists_capped_saturation e active off mono s cap
  by_cases passed : TestsHold tests (run e s g)
  · exact ⟨g, legal, within, passed, fun a ha hcap _ => dominates a ha hcap⟩
  · simp only [TestsHold, Classical.not_forall, Int.not_le] at passed
    obtain ⟨u, t, test, short⟩ := passed
    have smaller := (capped_feasible_iff_erase_of_test_short off within dominates test short).mp feasible
    obtain ⟨a, ha, hac, hat⟩ := feasible
    have positive := (short_test_cap_decrement e off s (dominates a ha hac) short (hat u t test)).1
    obtain ⟨w, hw, under, testsPassed, greatest⟩ :=
      exists_greatest_capped_test_prefix e active tests off mono s (g.erase u) smaller
    refine ⟨w, hw, fun v =>
      Nat.le_trans (under v) (Nat.le_trans (List.erase_sublist.count_le v) (within v)),
      testsPassed, ?_⟩
    intro b hb hbc hbt
    exact greatest b hb (short_test_cap_decrement e off s (dominates b hb hbc) short (hbt u t test)).2 hbt
termination_by cap.length
decreasing_by exact cap_erase_length_lt within positive

end LeanProofs.Research.NetworkLeastAction
