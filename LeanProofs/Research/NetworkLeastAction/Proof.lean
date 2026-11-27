import Lean

namespace LeanProofs.Research.NetworkLeastAction

variable {V : Type} [DecidableEq V]

abbrev Stock (V : Type) := V → Int

def fire (e : V → V → Int) (s : Stock V) (v : V) : Stock V :=
  fun u => s u + e v u

def run (e : V → V → Int) : Stock V → List V → Stock V
  | s, [] => s
  | s, v :: w => run e (fire e s v) w

def Legal (e : V → V → Int) (active : V → Int → Prop) : Stock V → List V → Prop
  | _, [] => True
  | s, v :: w => active v (s v) ∧ Legal e active (fire e s v) w

def Stable (active : V → Int → Prop) (s : Stock V) : Prop :=
  ∀ v, ¬ active v (s v)

omit [DecidableEq V] in
theorem run_perm (e : V → V → Int) (s : Stock V) {a b : List V}
    (h : a.Perm b) : run e s a = run e s b := by
  induction h generalizing s with
  | nil => rfl
  | cons x h ih => exact ih _
  | swap x y l =>
    simp only [run]
    congr 1
    funext u
    simp only [fire]
    omega
  | trans h₁ h₂ ih₁ ih₂ => exact (ih₁ s).trans (ih₂ s)

omit [DecidableEq V] in
theorem absent_nondecreasing (e : V → V → Int)
    (off : ∀ v u, v ≠ u → 0 ≤ e v u) (s : Stock V) (w : List V) (v : V)
    (absent : v ∉ w) : s v ≤ run e s w v := by
  induction w generalizing s with
  | nil => simp [run]
  | cons a w ih =>
    have ne : a ≠ v := fun h => absent (by simp [h])
    have tail : v ∉ w := fun h => absent (by simp [h])
    have h := ih (fire e s a) tail
    have h' := off a v ne
    simp only [run, fire] at h ⊢
    omega

theorem least_action (e : V → V → Int) (active : V → Int → Prop)
    (off : ∀ v u, v ≠ u → 0 ≤ e v u)
    (mono : ∀ v {x y}, x ≤ y → active v x → active v y)
    (s : Stock V) (legalWord budget : List V)
    (legal : Legal e active s legalWord)
    (stable : Stable active (run e s budget)) :
    ∀ v, legalWord.count v ≤ budget.count v := by
  induction legalWord generalizing s budget with
  | nil => simp
  | cons a w ih =>
    have present : a ∈ budget := by
      by_cases hmem : a ∈ budget
      · exact hmem
      · have h := absent_nondecreasing e off s budget a hmem
        exact False.elim (stable a (mono a h legal.1))
    have perm := List.perm_cons_erase present
    have stable' : Stable active (run e (fire e s a) (budget.erase a)) := by
      have eq := run_perm e s perm
      simpa only [run] using eq ▸ stable
    have bound := ih (fire e s a) (budget.erase a) legal.2 stable'
    intro v
    have counts := perm.count_eq v
    simp only [List.count_cons] at counts ⊢
    have h := bound v
    omega

/-- Threshold eligibility may also require any upward-closed local gate. -/
theorem least_action_threshold_gate (e : V → V → Int) (threshold : V → Int)
    (gate : V → Int → Prop)
    (off : ∀ v u, v ≠ u → 0 ≤ e v u)
    (gate_mono : ∀ v {x y}, x ≤ y → gate v x → gate v y)
    (s : Stock V) (legalWord budget : List V)
    (legal : Legal e (fun v x => threshold v ≤ x ∧ gate v x) s legalWord)
    (stable : Stable (fun v x => threshold v ≤ x ∧ gate v x) (run e s budget)) :
    ∀ v, legalWord.count v ≤ budget.count v := by
  apply least_action e (fun v x => threshold v ≤ x ∧ gate v x) off ?_ s legalWord budget legal stable
  intro v x y h ha
  exact ⟨Int.le_trans ha.1 h, gate_mono v h ha.2⟩

theorem terminal_perm (e : V → V → Int) (active : V → Int → Prop)
    (off : ∀ v u, v ≠ u → 0 ≤ e v u)
    (mono : ∀ v {x y}, x ≤ y → active v x → active v y)
    (s : Stock V) (a b : List V)
    (la : Legal e active s a) (lb : Legal e active s b)
    (sa : Stable active (run e s a)) (sb : Stable active (run e s b)) : a.Perm b := by
  apply List.perm_iff_count.mpr
  intro v
  exact Nat.le_antisymm (least_action e active off mono s a b la sb v)
    (least_action e active off mono s b a lb sa v)

theorem terminal_state_unique (e : V → V → Int) (active : V → Int → Prop)
    (off : ∀ v u, v ≠ u → 0 ≤ e v u)
    (mono : ∀ v {x y}, x ≤ y → active v x → active v y)
    (s : Stock V) (a b : List V)
    (la : Legal e active s a) (lb : Legal e active s b)
    (sa : Stable active (run e s a)) (sb : Stable active (run e s b)) :
    run e s a = run e s b :=
  run_perm e s (terminal_perm e active off mono s a b la lb sa sb)

abbrev History (V : Type) := V → Nat

def advance (h : History V) (w : List V) : History V := fun v => h v + w.count v

private theorem advance_cons (h : History V) (v : V) (w : List V) :
    advance h (v :: w) = advance (advance h [v]) w := by
  funext u
  simp [advance, List.count_cons, Nat.add_comm, Nat.add_left_comm]

/-- Eligibility can use a site's own firing number nonmonotonically, and the full public
history monotonically. The two arguments are kept separate. -/
def HistoryLegal (e : V → V → Int) (active : V → Nat → History V → Int → Prop) :
    Stock V → History V → List V → Prop
  | _, _, [] => True
  | s, h, v :: w => active v (h v) h (s v) ∧ HistoryLegal e active (fire e s v) (advance h [v]) w

def HistoryStable (active : V → Nat → History V → Int → Prop)
    (s : Stock V) (h : History V) : Prop := ∀ v, ¬ active v (h v) h (s v)

/-- A stabilizing script still bounds every legal trace with firing-dependent thresholds
and monotone prerequisites on how many times other sites have fired. -/
theorem history_least_action (e : V → V → Int) (active : V → Nat → History V → Int → Prop)
    (off : ∀ v u, v ≠ u → 0 ≤ e v u)
    (mono : ∀ v k {h h' : History V} {x y : Int}, (∀ u, h u ≤ h' u) → x ≤ y →
      active v k h x → active v k h' y)
    (s : Stock V) (h : History V) (legalWord budget : List V)
    (legal : HistoryLegal e active s h legalWord)
    (stable : HistoryStable active (run e s budget) (advance h budget)) :
    ∀ v, legalWord.count v ≤ budget.count v := by
  induction legalWord generalizing s h budget with
  | nil => simp
  | cons a w ih =>
    have present : a ∈ budget := by
      by_cases ha : a ∈ budget
      · exact ha
      · have hs := absent_nondecreasing e off s budget a ha
        have hh : ∀ u, h u ≤ advance h budget u := by intro u; simp [advance]
        have hown : advance h budget a = h a := by
          simp [advance, List.count_eq_zero.mpr ha]
        have fact := mono a (h a) hh hs legal.1
        rw [← hown] at fact
        exact False.elim (stable a fact)
    have perm := List.perm_cons_erase present
    have hs := run_perm e s perm
    have hh : advance h budget = advance h (a :: budget.erase a) := by
      funext u
      unfold advance
      rw [perm.count_eq u]
    rw [hs, hh, advance_cons] at stable
    have bound := ih (fire e s a) (advance h [a]) (budget.erase a) legal.2 stable
    intro v
    have counts := perm.count_eq v
    simp only [List.count_cons] at counts ⊢
    have bv := bound v
    omega

namespace CrossStockCounterexample

def start : Stock Bool := fun _ => 1

def effect (v u : Bool) : Int := if v = u then -1 else 0

def active (v : Bool) (s : Stock Bool) : Prop :=
  if v = false then 1 ≤ s false ∧ 1 ≤ s true else 1 ≤ s true

theorem active_monotone (v : Bool) (s t : Stock Bool)
    (h : ∀ u, s u ≤ t u) : active v s → active v t := by
  cases v <;> simp only [active, ↓reduceIte]
  · intro hs
    exact ⟨Int.le_trans hs.1 (h false), Int.le_trans hs.2 (h true)⟩
  · intro hs
    exact Int.le_trans hs (h true)

theorem first_firing_legal : active false start := by simp [active, start]

theorem budget_stable : ∀ v, ¬ active v (run effect start [true]) := by
  intro v
  cases v <;> simp [active, run, fire, effect, start]

theorem count_exceeds_budget : [false].count false > [true].count false := by decide

end CrossStockCounterexample

end LeanProofs.Research.NetworkLeastAction
