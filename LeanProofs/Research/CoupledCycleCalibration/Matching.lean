import LeanProofs.Research.CoupledCycleCalibration.SharedRepairs

namespace LeanProofs.Research.CoupledCycleCalibration.Matching

open LeanProofs.Research.CoupledCycleCalibration
open LeanProofs.Research.CalibrationIntervals (transfer)
open SharedRepairs

inductive Vertex (X Y Z : Type) (n : Nat) where
  | source (x : X)
  | triple (i : Fin n)
  | left (y : Y)
  | right (z : Z)
  deriving DecidableEq

inductive Arm where
  | input | left | right
  deriving DecidableEq

abbrev Edge (n : Nat) := Arm × Fin n

def edges (n : Nat) : List (Edge n) :=
  (List.finRange n).map (Arm.input, ·) ++ (List.finRange n).map (Arm.left, ·) ++
    (List.finRange n).map (Arm.right, ·)

def arc (T : Fin n → X × Y × Z) : Edge n → Arc (Vertex X Y Z n)
  | (.input, i) => ⟨.source (T i).1, .triple i, 2⟩
  | (.left, i) => ⟨.triple i, .left (T i).2.1, 1⟩
  | (.right, i) => ⟨.triple i, .right (T i).2.2, 1⟩

def baseMoment : Vertex X Y Z n → Int
  | .source _ => 1
  | .triple _ => 0
  | .left _ | .right _ => -1

def load [DecidableEq A] (proj : Fin n → A) (w : Fin n → Int) (a : A) : Int :=
  ((List.finRange n).map fun i => if proj i = a then w i else 0).sum

def Cover [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (T : Fin n → X × Y × Z) (d : Int) (w : Fin n → Int) : Prop :=
  (∀ i, 0 ≤ w i ∧ w i ≤ d) ∧
  (∀ x, load (fun i => (T i).1) w x = d) ∧
  (∀ y, load (fun i => (T i).2.1) w y = d) ∧
  (∀ z, load (fun i => (T i).2.2) w z = d)

def Feasible [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (T : Fin n → X × Y × Z) (d v : Int) (q : Edge n → Int) : Prop :=
  (∀ e, 0 ≤ q e ∧ q e ≤ d) ∧
    ∀ u, ∃ x, Fits
      (transfer (balancedPair (d * baseMoment u)) (netAt (edges n) (arc T) q u)) 2 x (d * v)

def lift (w : Fin n → Int) (e : Edge n) : Int := w e.2

private theorem sum_zero (l : List A) : (l.map fun _ => (0 : Int)).sum = 0 := by
  induction l <;> simp_all

private theorem sum_nonneg (l : List A) (f : A → Int) (h : ∀ a, 0 ≤ f a) :
    0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simpa using Int.add_nonneg (h a) ih

private theorem sum_neg (l : List A) (f : A → Int) :
    (l.map fun a => -f a).sum = -(l.map f).sum := by
  induction l <;> simp_all <;> omega

private theorem load_nonneg [DecidableEq A] (proj : Fin n → A) (w : Fin n → Int)
    (h : ∀ i, 0 ≤ w i) (a : A) : 0 ≤ load proj w a := by
  apply sum_nonneg
  intro i
  split <;> simp [h]

private theorem sum_point [DecidableEq A] (l : List A) (h : l.Nodup) (f : A → Int) (a : A) :
    (l.map fun i => if i = a then f i else 0).sum = if a ∈ l then f a else 0 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hin, hl⟩ := List.nodup_cons.mp h
    by_cases hi : i = a
    · subst i
      simp [ih hl, hin]
    · have hn : a ≠ i := Ne.symm hi
      simp [ih hl, hi, hn]

private theorem sum_fin_point (f : Fin n → Int) (i : Fin n) :
    ((List.finRange n).map fun j => if j = i then f j else 0).sum = f i := by
  rw [sum_point _ (List.nodup_finRange n)]
  simp

variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

private theorem net_equations (T : Fin n → X × Y × Z) (q : Edge n → Int) (u : Vertex X Y Z n) :
    netAt (edges n) (arc T) q u = match u with
      | .source x => -load (fun i => (T i).1) (fun i => q (.input, i)) x
      | .triple i => 2 * q (.input, i) - q (.left, i) - q (.right, i)
      | .left y => load (fun i => (T i).2.1) (fun i => q (.left, i)) y
      | .right z => load (fun i => (T i).2.2) (fun i => q (.right, i)) z := by
  cases u <;>
    simp [edges, arc, netAt, Arc.contribution, load,
      Function.comp_def, sum_zero, sum_fin_point, sum_neg] <;> omega

theorem cover_lifts (T : Fin n → X × Y × Z) (h : Cover T d w) : Feasible T d 0 (lift w) := by
  refine ⟨fun e => h.1 e.2, ?_⟩
  intro u
  apply (pair_closes_iff ..).mpr
  rw [net_equations]
  cases u with
  | source x => simp [baseMoment, lift, h.2.1 x]; omega
  | triple i => simp [baseMoment, lift]; omega
  | left y => simp [baseMoment, lift, h.2.2.1 y]; omega
  | right z => simp [baseMoment, lift, h.2.2.2 z]; omega

theorem feasible_binary_iff (T : Fin n → X × Y × Z) (x₀ : X) (y₀ : Y)
    (q : Edge n → Int) (v : Int) :
    Feasible T 1 v q ↔ v = 0 ∧ ∃ w, Cover T 1 w ∧ q = lift w := by
  constructor
  · rintro ⟨hq, hp⟩
    have eqs (u : Vertex X Y Z n) := (pair_closes_iff ..).mp (hp u)
    have hs := eqs (.source x₀)
    have hy := eqs (.left y₀)
    rw [net_equations] at hs hy
    simp [baseMoment] at hs hy
    have low := load_nonneg (fun i => (T i).2.1) (fun i => q (.left, i)) (fun i => (hq _).1) y₀
    have high := load_nonneg (fun i => (T i).1) (fun i => q (.input, i)) (fun i => (hq _).1) x₀
    have hz : v = 0 := zero_slope_of_bounds 1 v (by decide) (by simp; omega) (by simp; omega)
    subst v
    let w (i : Fin n) := q (.input, i)
    have same : q = lift w := by
      funext ⟨arm, i⟩
      have h := eqs (.triple i)
      rw [net_equations] at h
      simp [baseMoment] at h
      have hh := binary_gain_two_balance (q (.input, i)) (q (.left, i)) (q (.right, i))
        (hq (.left, i)) (hq (.right, i)) (by omega)
      cases arm with
      | input => rfl
      | left => exact hh.1.symm
      | right => exact hh.2.symm
    refine ⟨rfl, w, ⟨fun i => hq (.input, i), ?_, ?_, ?_⟩, same⟩
    · intro x
      have h := eqs (.source x)
      rw [net_equations, same] at h
      simp [baseMoment, lift, w] at h ⊢
      omega
    · intro y
      have h := eqs (.left y)
      rw [net_equations, same] at h
      simp [baseMoment, lift, w] at h ⊢
      omega
    · intro z
      have h := eqs (.right z)
      rw [net_equations, same] at h
      simp [baseMoment, lift, w] at h ⊢
      omega
  · rintro ⟨rfl, w, hw, rfl⟩
    exact cover_lifts T hw

theorem closes_iff_perfect_matching (T : Fin n → X × Y × Z) (x₀ : X) (y₀ : Y) :
    (∃ v q, Feasible T 1 v q) ↔ ∃ w, Cover T 1 w := by
  constructor
  · rintro ⟨v, q, h⟩
    obtain ⟨_, w, hw, _⟩ := (feasible_binary_iff T x₀ y₀ q v).mp h
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    exact ⟨0, lift w, cover_lifts T hw⟩

def evenParity (i : Fin 4) : Bool × Bool × Bool :=
  [(false, false, false), (false, true, true), (true, false, true), (true, true, false)][i.val]

theorem even_parity_two_grid : ∃ q, Feasible evenParity 2 0 q := by
  refine ⟨lift (fun _ => 1), cover_lifts evenParity ?_⟩
  exact ⟨fun _ => by change 0 ≤ (1 : Int) ∧ (1 : Int) ≤ 2; decide, fun x => by cases x <;> decide,
    fun y => by cases y <;> decide, fun z => by cases z <;> decide⟩

theorem even_parity_no_binary : ¬ ∃ v q, Feasible evenParity 1 v q := by
  rw [closes_iff_perfect_matching evenParity false false]
  rintro ⟨w, _, hx, hy, hz⟩
  have a := hx false
  have b := hy false
  have c := hz false
  have e := hx true
  change w 0 + (w 1 + (0 + (0 + 0))) = 1 at a
  change w 0 + (0 + (w 2 + (0 + 0))) = 1 at b
  change w 0 + (0 + (0 + (w 3 + 0))) = 1 at c
  change 0 + (0 + (w 2 + (w 3 + 0))) = 1 at e
  omega

end LeanProofs.Research.CoupledCycleCalibration.Matching
