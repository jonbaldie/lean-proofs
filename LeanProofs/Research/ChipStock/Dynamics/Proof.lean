import LeanProofs.Research.ChipStock.Dynamics.Round

namespace LeanProofs.Research.ChipFiringStar

open LeanProofs.Research.NetworkLeastAction

namespace Star

variable {d : Nat} (A : Star d)

/-- The first drained round at which the leaf stock reaches the threshold. -/
def FirstCrossing (K t : Nat) : Prop :=
  K ≤ A.profile t ∧ ∀ j < t, A.profile j < K

/-- A terminal word can use any order of legal individual firings. -/
def Terminal (hub : Nat) (w : List (Vertex d)) : Prop :=
  Legal A.effect A.active (A.initial hub) w ∧ Stable A.active (run A.effect (A.initial hub) w)

private theorem run_append (s : Stock (Vertex d)) (a b : List (Vertex d)) :
    run A.effect s (a ++ b) = run A.effect (run A.effect s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem legal_append (s : Stock (Vertex d)) (a b : List (Vertex d))
    (ha : Legal A.effect A.active s a) (hb : Legal A.effect A.active (run A.effect s a) b) :
    Legal A.effect A.active s (a ++ b) := by
  induction a generalizing s with
  | nil => exact hb
  | cons _ _ ih => exact ⟨ha.1, ih _ ha.2 hb⟩

variable {A} {hub K : Nat}

/-- Each earlier guard is checked before the corresponding hub firing. -/
theorem reach_drained (stock : (hub : Int) + (A.profile 0 : Int) = (d : Int) + (K : Int) - 1)
    (t : Nat) (before : ∀ j < t, A.profile j < K) :
    ∃ w, Legal A.effect A.active (A.initial hub) w ∧
      run A.effect (A.initial hub) w = A.drained ((d : Int) + (K : Int) - 1) t ∧
      w.count none = t := by
  induction t with
  | zero =>
    refine ⟨[], trivial, ?_, rfl⟩
    exact (A.initial_eq_drained hub).trans (by rw [stock])
  | succ t ih =>
    obtain ⟨u, hu, state, count⟩ := ih (fun j hj => before j (by omega))
    obtain ⟨v, hv, next, one⟩ := A.legal_round _ t ((A.hub_guard K t).2 (before t (by omega)))
    refine ⟨u ++ v, A.legal_append _ _ _ hu (state ▸ hv), ?_, ?_⟩
    · rw [A.run_append, state, next]
    · rw [List.count_append, count, one]

private theorem crossing_or_below (A : Star d) (K n : Nat) :
    (∃ t < n, A.FirstCrossing K t) ∨ (∀ j < n, A.profile j < K) := by
  induction n with
  | zero => exact Or.inr (by omega)
  | succ n ih =>
    cases ih with
    | inl hit =>
      obtain ⟨t, ht, first⟩ := hit
      exact Or.inl ⟨t, by omega, first⟩
    | inr before =>
      by_cases hn : K ≤ A.profile n
      · exact Or.inl ⟨n, by omega, hn, before⟩
      · right
        intro j hj
        by_cases h : j = n
        · subst j; omega
        · exact before j (by omega)

/-- A first crossing has a legal terminal realization, including a crossing at time zero. -/
theorem terminal_of_firstCrossing
    (stock : (hub : Int) + (A.profile 0 : Int) = (d : Int) + (K : Int) - 1)
    {t : Nat} (first : A.FirstCrossing K t) :
    ∃ w, A.Terminal hub w ∧ w.count none = t := by
  obtain ⟨w, legal, state, count⟩ := reach_drained stock t first.2
  exact ⟨w, ⟨legal, state ▸ (A.drained_stable K t).2 first.1⟩, count⟩

/-- The hub count of every legal terminal word is the first crossing time. -/
theorem firstCrossing_of_terminal
    (stock : (hub : Int) + (A.profile 0 : Int) = (d : Int) + (K : Int) - 1)
    {w : List (Vertex d)} (terminal : A.Terminal hub w) : A.FirstCrossing K (w.count none) := by
  cases crossing_or_below A K (w.count none + 1) with
  | inl hit =>
    obtain ⟨t, _, first⟩ := hit
    obtain ⟨u, hu, count⟩ := terminal_of_firstCrossing stock first
    have perm := terminal_perm A.effect A.active A.off A.mono (A.initial hub) w u
      terminal.1 hu.1 terminal.2 hu.2
    rwa [(perm.count_eq none).trans count]
  | inr before =>
    obtain ⟨u, hu, _, count⟩ := reach_drained stock _ before
    have bound := least_action A.effect A.active A.off A.mono (A.initial hub) u w hu terminal.2 none
    have countHub (v : List (Vertex d)) :
        @List.count _ instBEqOfDecidableEq none v = v.count none := by
      induction v with
      | nil => rfl
      | cons x xs ih => cases x <;> simp [ih]
    rw [countHub, countHub] at bound
    omega

theorem terminal_count_iff_firstCrossing
    (stock : (hub : Int) + (A.profile 0 : Int) = (d : Int) + (K : Int) - 1) (t : Nat) :
    (∃ w, A.Terminal hub w ∧ w.count none = t) ↔ A.FirstCrossing K t := by
  constructor
  · rintro ⟨w, terminal, rfl⟩
    exact firstCrossing_of_terminal stock terminal
  · exact terminal_of_firstCrossing stock

theorem terminal_iff_exists_firstCrossing
    (stock : (hub : Int) + (A.profile 0 : Int) = (d : Int) + (K : Int) - 1) :
    (∃ w, A.Terminal hub w) ↔ ∃ t, A.FirstCrossing K t := by
  constructor
  · rintro ⟨w, terminal⟩
    exact ⟨_, firstCrossing_of_terminal stock terminal⟩
  · rintro ⟨t, first⟩
    obtain ⟨w, terminal, _⟩ := terminal_of_firstCrossing stock first
    exact ⟨w, terminal⟩

theorem terminal_iff_exists_hit
    (stock : (hub : Int) + (A.profile 0 : Int) = (d : Int) + (K : Int) - 1) :
    (∃ w, A.Terminal hub w) ↔ ∃ t, K ≤ A.profile t := by
  rw [terminal_iff_exists_firstCrossing stock]
  constructor
  · rintro ⟨t, first⟩
    exact ⟨t, first.1⟩
  · rintro ⟨t, hit⟩
    cases crossing_or_below A K (t + 1) with
    | inl first => obtain ⟨j, _, hj⟩ := first; exact ⟨j, hj⟩
    | inr below => have := below t (by omega); omega

theorem terminal_iff_hit_within_period
    (stock : (hub : Int) + (A.profile 0 : Int) = (d : Int) + (K : Int) - 1) :
    (∃ w, A.Terminal hub w) ↔ ∃ t < A.jointPeriod, K ≤ A.profile t :=
  (terminal_iff_exists_hit stock).trans (A.exists_hit_iff_within_period K)

end Star
end LeanProofs.Research.ChipFiringStar
