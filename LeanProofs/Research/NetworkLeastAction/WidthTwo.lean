import LeanProofs.Research.NetworkLeastAction.CrossStock

namespace LeanProofs.Research.NetworkLeastAction.WidthTwo

abbrev Literal (n : Nat) := Fin n × Bool
abbrev Formula (n m : Nat) := Fin m → List (Literal n)

def Satisfiable (F : Formula n m) : Prop :=
  ∃ a : Fin n → Bool, ∀ c, ∃ l ∈ F c, a l.1 = l.2

inductive Vertex (n m : Nat) where
  | pick (l : Literal n)
  | credit (c : Fin m)
  | cut
  | probe
  deriving DecidableEq

open Vertex

@[simp] def spends : Vertex n m → Prop
  | .credit _ => False
  | _ => True

def start : Stock (Vertex n m)
  | .credit _ => 0
  | _ => 1

def effect (F : Formula n m) (v : Vertex n m) : Vertex n m → Int
  | .credit c => match v with
    | .pick l => if l ∈ F c then 1 else 0
    | _ => 0
  | .pick l => if v = .pick l then -1 else 0
  | .cut => if v = .cut then -1 else 0
  | .probe => if v = .probe then -1 else 0

def active (v : Vertex n m) (s : Stock (Vertex n m)) : Prop :=
  match v with
  | .pick l => 1 ≤ s (.pick l)
  | .credit _ => False
  | .cut => 1 ≤ s .cut
  | .probe => 1 ≤ s .probe ∧ 1 ≤ s .cut ∧ (∀ c, 1 ≤ s (.credit c)) ∧
      ∀ i, 1 ≤ s (.pick (i, true)) ∨ 1 ≤ s (.pick (i, false))

def probeClauses (n m : Nat) : List (List (Vertex n m)) :=
  [.probe] :: [.cut] :: ((List.finRange m).map (fun c => [.credit c]) ++
    (List.finRange n).map (fun i => [.pick (i, true), .pick (i, false)]))

theorem probe_width_two (C : List (Vertex n m)) (h : C ∈ probeClauses n m) :
    C.length ≤ 2 := by
  simp only [probeClauses, List.mem_append, List.mem_cons, List.mem_map] at h
  rcases h with rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp

theorem probe_is_positive_cnf (s : Stock (Vertex n m)) :
    active .probe s ↔ ∀ C ∈ probeClauses n m, ∃ u ∈ C, 1 ≤ s u := by
  rw [probeClauses, List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_append]
  simp only [active, List.forall_mem_map, List.mem_finRange, true_implies, List.mem_cons,
    List.not_mem_nil, or_false, or_and_right, exists_or, exists_eq_left]

theorem effect_offdiag (F : Formula n m) (v u : Vertex n m) (h : v ≠ u) :
    0 ≤ effect F v u := by
  cases u <;> simp only [effect, h, ite_false, Int.le_refl]
  cases v <;> simp
  split <;> omega

theorem offdiag_transfer (F : Formula n m) (v u : Vertex n m) (h : v ≠ u)
    (hne : effect F v u ≠ 0) : ∃ l c, v = .pick l ∧ u = .credit c ∧ effect F v u = 1 := by
  cases u <;> simp only [effect, h, ite_false, ne_eq] at hne
  case credit c =>
    cases v with
    | pick l =>
      by_cases hl : l ∈ F c
      · exact ⟨l, c, rfl, rfl, by simp [effect, hl]⟩
      · simp [hl] at hne
    | _ => exact False.elim (hne rfl)
  all_goals exact False.elim (hne trivial)

theorem ordinary_local (v : Vertex n m) (h : v ≠ .probe) (s : Stock (Vertex n m)) :
    active v s ↔ spends v ∧ 1 ≤ s v := by
  cases v <;> simp_all [active]

theorem monotone (v : Vertex n m) (s t : Stock (Vertex n m))
    (h : ∀ u, s u ≤ t u) (a : active v s) : active v t := by
  cases v with
  | pick l => exact Int.le_trans a (h (.pick l))
  | credit => exact a
  | cut => exact Int.le_trans a (h .cut)
  | probe =>
    exact ⟨Int.le_trans a.1 (h .probe), Int.le_trans a.2.1 (h .cut),
      fun c => Int.le_trans (a.2.2.1 c) (h (.credit c)),
      fun i => (a.2.2.2 i).imp (fun h' => Int.le_trans h' (h _))
        (fun h' => Int.le_trans h' (h _))⟩

private theorem spend_effect (F : Formula n m) (v u : Vertex n m) (hu : spends u) :
    effect F v u = if v = u then -1 else 0 := by
  cases u <;> simp_all [effect]

private theorem spend_stock (F : Formula n m) (s : Stock (Vertex n m))
    (w : List (Vertex n m)) (u : Vertex n m) (hu : spends u) :
    run (effect F) s w u = s u - (w.count u : Int) := by
  induction w generalizing s with
  | nil => simp [run]
  | cons v w ih =>
    simp only [run, ih, fire, spend_effect F v u hu]
    by_cases h : v = u
    · subst v
      simp only [ite_true, List.count_cons_self, Int.natCast_succ]
      omega
    · simp [h]

private theorem start_spend (u : Vertex n m) (hu : spends u) : start u = 1 := by
  cases u <;> simp_all [start]

private theorem live_iff_absent (F : Formula n m) (w : List (Vertex n m))
    (u : Vertex n m) (hu : spends u) : 1 ≤ run (effect F) start w u ↔ u ∉ w := by
  rw [spend_stock F start w u hu, start_spend u hu, ← List.count_eq_zero]
  omega

private theorem credit_stock (F : Formula n m) (s : Stock (Vertex n m))
    (w : List (Vertex n m)) (c : Fin m) (hs : 0 ≤ s (.credit c)) :
    1 ≤ run (effect F) s w (.credit c) ↔
      1 ≤ s (.credit c) ∨ ∃ l, .pick l ∈ w ∧ l ∈ F c := by
  induction w generalizing s with
  | nil => simp [run]
  | cons v w ih =>
    have he := by
      show 0 ≤ effect F v (.credit c)
      cases v <;> simp only [effect]
      · split <;> omega
      all_goals omega
    have hk : 0 ≤ fire (effect F) s v (.credit c) := by
      simp [fire]; omega
    rw [run, ih _ hk]
    cases v with
    | pick l =>
      simp only [fire, effect]
      by_cases h : l ∈ F c
      · have h' : 1 ≤ s (.credit c) + 1 := by omega
        simp only [h, ite_true, h', true_or, true_iff]
        exact Or.inr ⟨l, List.mem_cons_self, h⟩
      · simp only [h, ite_false, Int.add_zero, List.mem_cons, pick.injEq]
        constructor
        · rintro (h' | ⟨l', hw, hc⟩)
          · exact Or.inl h'
          · exact Or.inr ⟨l', Or.inr hw, hc⟩
        · rintro (h' | ⟨l', hw | hw, hc⟩)
          · exact Or.inl h'
          · subst l'; contradiction
          · exact Or.inr ⟨l', hw, hc⟩
    | credit | cut | probe => simp [fire, effect]

private theorem credit_iff (F : Formula n m) (w : List (Vertex n m)) (c : Fin m) :
    1 ≤ run (effect F) start w (.credit c) ↔ ∃ l, .pick l ∈ w ∧ l ∈ F c := by
  simpa [start] using credit_stock F start w c (by simp [start])

private theorem legal_count_le (F : Formula n m) (s : Stock (Vertex n m))
    (w : List (Vertex n m)) (h : StockLegal (effect F) active s w) (u : Vertex n m)
    (hu : spends u) : (w.count u : Int) ≤ max 0 (s u) := by
  induction w generalizing s with
  | nil => simp only [List.count_nil, Int.natCast_zero]; omega
  | cons v w ih =>
    have ht := ih _ h.2
    simp only [fire, spend_effect F v u hu] at ht
    by_cases hv : v = u
    · subst v
      have hl : 1 ≤ s u := by
        have ha := h.1
        cases u <;> simp_all [active]
      simp only [ite_true] at ht
      simp only [List.count_cons_self, Int.natCast_succ]
      omega
    · simpa [hv] using ht

private theorem legal_credit_absent (F : Formula n m) (s : Stock (Vertex n m))
    (w : List (Vertex n m)) (h : StockLegal (effect F) active s w) (c : Fin m) :
    .credit c ∉ w := by
  induction w generalizing s with
  | nil => simp
  | cons v w ih =>
    rintro hw
    rcases List.mem_cons.mp hw with hv | hw
    · subst v; exact h.1
    · exact ih _ h.2 hw

theorem legal_one_shot (F : Formula n m) (w : List (Vertex n m))
    (h : StockLegal (effect F) active start w) : w.Nodup := by
  rw [List.nodup_iff_count]
  intro u
  by_cases hu : spends u
  · have hc := legal_count_le F start w h u hu
    rw [start_spend u hu] at hc
    omega
  · cases u with
    | credit c => simp [List.count_eq_zero.mpr (legal_credit_absent F start w h c)]
    | pick | cut | probe => exact False.elim (hu trivial)

private def Plain : Vertex n m → Prop
  | .pick _ | .cut => True
  | _ => False

private theorem plain_legal (F : Formula n m) (s : Stock (Vertex n m))
    (w : List (Vertex n m)) (hd : w.Nodup) (hp : ∀ v ∈ w, Plain v)
    (hs : ∀ v ∈ w, 1 ≤ s v) : StockLegal (effect F) active s w := by
  induction w generalizing s with
  | nil => trivial
  | cons v w ih =>
    have hv := hp v List.mem_cons_self
    have hstock := hs v List.mem_cons_self
    have hd' := List.nodup_cons.mp hd
    refine ⟨?_, ih _ hd'.2 (fun u hu => hp u (List.mem_cons_of_mem _ hu)) ?_⟩
    · cases v with
      | pick | cut => exact hstock
      | credit | probe => exact False.elim hv
    · intro u hu
      have hu' := List.mem_cons_of_mem v hu
      have huPlain := hp u hu'
      have hsp : spends u := by
        cases u <;> first | trivial | exact False.elim huPlain
      have hne : v ≠ u := fun eq => hd'.1 (eq ▸ hu)
      simpa [fire, spend_effect F v u hsp, hne] using hs u hu'

private def choices (a : Fin n → Bool) : List (Vertex n m) :=
  (List.finRange n).map (fun i => .pick (i, a i))

private theorem mem_choices (a : Fin n → Bool) (l : Literal n) :
    (.pick l : Vertex n m) ∈ choices a ↔ a l.1 = l.2 := by
  rcases l with ⟨i, b⟩
  simp [choices, Prod.mk.injEq]

private theorem choices_nodup (a : Fin n → Bool) : (choices (m := m) a).Nodup := by
  rw [choices, List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact (List.nodup_finRange n).imp (by simp +contextual [Prod.mk.injEq])

private theorem choices_legal (F : Formula n m) (a : Fin n → Bool) :
    StockLegal (effect F) active start (choices a) := by
  apply plain_legal F start _ (choices_nodup a)
  · intro v h; simp [choices, List.mem_map] at h
    obtain ⟨i, rfl⟩ := h; trivial
  · intro v h; simp [choices] at h
    obtain ⟨i, rfl⟩ := h; simp [start]

def budget (n m : Nat) : List (Vertex n m) :=
  .cut :: (choices (fun _ => false) ++ choices (fun _ => true))

theorem budget_omits_probe : (.probe : Vertex n m) ∉ budget n m := by
  simp [budget, choices]

private theorem budget_contains (u : Vertex n m) (h : Plain u) : u ∈ budget n m := by
  cases u <;> simp_all [budget, Plain, mem_choices]

theorem budget_legal (F : Formula n m) : StockLegal (effect F) active start (budget n m) := by
  apply plain_legal F start
  · rw [budget, List.nodup_cons, List.nodup_iff_pairwise_ne, List.pairwise_append]
    refine ⟨by simp [choices], choices_nodup _, choices_nodup _, ?_⟩
    intro u hu v hv eq; subst v
    simp [choices] at hu
    obtain ⟨i, rfl⟩ := hu
    simp [mem_choices] at hv
  · intro v h
    simp [budget] at h
    rcases h with rfl | h | h
    · trivial
    all_goals
      simp [choices, List.mem_map] at h
      obtain ⟨i, rfl⟩ := h
      trivial
  · intro v h
    simp [budget] at h
    rcases h with rfl | h | h
    · simp [start]
    all_goals
      simp [choices] at h
      obtain ⟨i, rfl⟩ := h
      simp [start]

theorem budget_stable (F : Formula n m) :
    StockStable active (run (effect F) start (budget n m)) := by
  have cut_off : ¬ 1 ≤ run (effect F) start (budget n m) .cut :=
    fun h => (live_iff_absent F _ .cut trivial).mp h (budget_contains .cut trivial)
  intro v
  cases v with
  | credit => exact id
  | cut => exact cut_off
  | pick l =>
    exact fun h => (live_iff_absent F _ (.pick l) trivial).mp h (budget_contains (.pick l) trivial)
  | probe => exact fun h => cut_off h.2.1

private theorem sat_of_probe (F : Formula n m) (w : List (Vertex n m))
    (h : active .probe (run (effect F) start w)) : Satisfiable F := by
  let a : Fin n → Bool := fun i => decide ((.pick (i, true) : Vertex n m) ∈ w)
  refine ⟨a, fun c => ?_⟩
  obtain ⟨⟨i, b⟩, hw, hc⟩ := (credit_iff F w c).mp (h.2.2.1 c)
  refine ⟨(i, b), hc, ?_⟩
  cases b with
  | true => simp [a, hw]
  | false =>
    have hf := (h.2.2.2 i).resolve_right
      (fun hs => (live_iff_absent F w (.pick (i, false)) trivial).mp hs hw)
    simp [a, (live_iff_absent F w (.pick (i, true)) trivial).mp hf]

private theorem probe_of_sat (F : Formula n m) (a : Fin n → Bool)
    (h : ∀ c, ∃ l ∈ F c, a l.1 = l.2) : active .probe (run (effect F) start (choices a)) := by
  refine ⟨(live_iff_absent F _ .probe trivial).mpr (by simp [choices]),
    (live_iff_absent F _ .cut trivial).mpr (by simp [choices]), ?_, ?_⟩
  · intro c
    obtain ⟨l, hc, ha⟩ := h c
    exact (credit_iff F _ c).mpr ⟨l, (mem_choices a l).mpr ha, hc⟩
  · intro i
    rw [live_iff_absent F _ (.pick (i, true)) trivial,
      live_iff_absent F _ (.pick (i, false)) trivial, mem_choices, mem_choices]
    cases a i <;> simp

theorem budget_bounds_iff_unsatisfiable (F : Formula n m) :
    Bounds (effect F) active start (budget n m) ↔ ¬ Satisfiable F := by
  constructor
  · intro hb ⟨a, ha⟩
    have hw : StockLegal (effect F) active start (choices a ++ [.probe]) :=
      (stockLegal_append ..).mpr ⟨choices_legal F a, probe_of_sat F a ha, trivial⟩
    have hn := hb _ hw .probe
    simp only [List.count_append, List.count_singleton_self,
      List.count_eq_zero.mpr budget_omits_probe] at hn
    omega
  · intro hu w hw v
    cases v with
    | credit c => simp [List.count_eq_zero.mpr (legal_credit_absent F start w hw c)]
    | cut =>
      have hl := legal_count_le F start w hw .cut trivial
      have hp := List.count_pos_iff.mpr (budget_contains (.cut : Vertex n m) trivial)
      simp [start] at hl
      omega
    | pick l =>
      have hl := legal_count_le F start w hw (.pick l) trivial
      have hp := List.count_pos_iff.mpr (budget_contains (.pick l : Vertex n m) trivial)
      simp [start] at hl
      omega
    | probe =>
      suffices .probe ∉ w by simp [List.count_eq_zero.mpr this]
      intro hm
      obtain ⟨pre, post, rfl⟩ := List.append_of_mem hm
      exact hu (sat_of_probe F pre ((stockLegal_append ..).mp hw).2.1)

theorem terminal_budget_reduction (F : Formula n m) :
    StockLegal (effect F) active start (budget n m) ∧
    StockStable active (run (effect F) start (budget n m)) ∧
    (.probe : Vertex n m) ∉ budget n m ∧
    (Bounds (effect F) active start (budget n m) ↔ ¬ Satisfiable F) :=
  ⟨budget_legal F, budget_stable F, budget_omits_probe, budget_bounds_iff_unsatisfiable F⟩

end LeanProofs.Research.NetworkLeastAction.WidthTwo
