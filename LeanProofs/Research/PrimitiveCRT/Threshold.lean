import LeanProofs.Research.PrimitiveCRT.Cycle
import LeanProofs.Research.PrimitiveCRT.Primitive
import LeanProofs.Research.PrimitiveCRT.Projection
import LeanProofs.Research.PrimitiveCRT.Packing
import LeanProofs.Research.PrimitiveCRT.Runs

namespace LeanProofs.Research.PrimitiveCRT

open _root_.PrimitiveCRT.Chord

/-- Each list enumerates a set without repetitions. Residue agreement uses multiplicities. -/
def HasPrimitive (p q n k : Nat) : Prop :=
  ∃ U V : List Nat, PrimitivePair p q U V ∧ U.length = k ∧
    (∀ a ∈ U, a < n) ∧ (∀ b ∈ V, b < n)

theorem primitive_iff_cycle {p q n k : Nat} (hk : 2 ≤ k) :
    HasPrimitive p q n k ↔ Nonempty (SiteCycle p q n k) := by
  constructor
  · rintro ⟨U,V,h,rfl,hu,hv⟩
    obtain ⟨C,_,_⟩ := h.exists_siteCycle hu hv
    exact ⟨C⟩
  · rintro ⟨C⟩
    refine ⟨_,_,C.primitivePair hk,List.length_ofFn,?_,?_⟩
    · intro a ha
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
      exact C.boundA i
    · intro b hb
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
      exact C.boundB i

theorem HasPrimitive.mono {p q n m k : Nat} (h : HasPrimitive p q n k) (le : n ≤ m) :
    HasPrimitive p q m k := by
  obtain ⟨U,V,hk,hU,hu,hv⟩ := h
  exact ⟨U,V,hk,hU,fun x hx => Nat.lt_of_lt_of_le (hu x hx) le,
    fun x hx => Nat.lt_of_lt_of_le (hv x hx) le⟩

def criterion (p q r k : Nat) : Prop :=
  Run (marked p q r) (k-2) ∨ Separated (marked p q r) (p-k)

theorem collision_iff_chords {p q r k : Nat} (co : Nat.Coprime p q)
    (hpq : p < q) (hk : 3 ≤ k) (hkp : k ≤ p) (hr : r ≤ p) :
    HasPrimitive p q (2*q+r) k ↔ criterion p q r k := by
  rw [primitive_iff_cycle (by omega)]
  constructor
  · rintro ⟨C⟩
    exact (cycle_iff hk hkp _).mp (C.project co hpq hr (by omega) (by omega))
  · rintro (h|h)
    · exact run_lift co hpq hk hkp h
    · exact separated_lift co hpq hk hkp h

def meets (p q r k : Nat) : Bool :=
  let test (x : Fin p) := decide (row p q x.val < r)
  hasRun test (k-2) || decide (p-k ≤ circleScore p test)

theorem meets_spec {p q r k : Nat} (hp : 2 ≤ p) :
    meets p q r k = true ↔ criterion p q r k := by
  let test (x : Fin p) := decide (row p q x.val < r)
  change (hasRun test (k-2) || decide (p-k ≤ circleScore p test)) = true ↔ _
  rw [Bool.or_eq_true,decide_eq_true_eq,hasRun_spec, ← separated_iff_score hp]
  simp only [criterion,test,decide_eq_true_eq]
  rfl

private theorem all_marks {p q k : Nat} (hp : 0 < p) : criterion p q p k := by
  exact Or.inl ⟨⟨0,hp⟩,fun _ _ => Nat.mod_lt _ hp⟩

private theorem no_marks {p q k : Nat} (hk : 3 ≤ k) (hkp : k < p) :
    ¬ criterion p q 0 k := by
  rintro (⟨s,run⟩ | ⟨os,_,len,om⟩)
  · exact Nat.not_lt_zero _ (run 0 (by omega))
  · cases os with
    | nil => simp at len; omega
    | cons x xs =>
      obtain ⟨_,hh,_⟩ := (om x (List.mem_cons_self ..)).1
      exact Nat.not_lt_zero _ hh

private def lowerBound (test : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, _, hi => hi
  | fuel+1, lo, hi =>
    if lo < hi then
      let mid := (lo+hi)/2
      if test mid then lowerBound test fuel lo mid else lowerBound test fuel (mid+1) hi
    else hi

private theorem lowerBound_spec (test : Nat → Bool) (fuel lo hi : Nat)
    (width : hi-lo ≤ fuel) (le : lo ≤ hi) (hit : test hi = true)
    (prior : ∀ j, j < lo → test j = false)
    (mono : ∀ i j, i ≤ j → j ≤ hi → test i = true → test j = true) :
    let a := lowerBound test fuel lo hi
    a ≤ hi ∧ test a = true ∧ ∀ j, j ≤ hi → test j = true → a ≤ j := by
  induction fuel generalizing lo hi with
  | zero =>
    refine ⟨Nat.le_refl _,hit,fun j _ good => ?_⟩
    by_cases hj : j < lo
    · simp [prior j hj] at good
    · change hi ≤ j; omega
  | succ f ih =>
    simp only [lowerBound]
    split <;> rename_i h
    · let mid := (lo+hi)/2
      have hm : lo ≤ mid ∧ mid < hi := by dsimp [mid]; omega
      by_cases ok : test mid = true
      · simp only [show test ((lo+hi)/2) = true from ok, ite_true]
        obtain ⟨bound,yes,minimal⟩ := ih lo mid (by omega) hm.1 ok prior
          (fun i j h₁ h₂ => mono i j h₁ (by omega))
        refine ⟨Nat.le_trans bound (Nat.le_of_lt hm.2),yes,fun j _ good => ?_⟩
        by_cases hj : j ≤ mid
        · exact minimal j hj good
        · exact Nat.le_trans bound (by omega)
      · simp only [show ¬test ((lo+hi)/2) = true from ok]
        have pr (j : Nat) (hj : j < mid+1) : test j = false := by
          cases eq : test j
          · rfl
          · exact False.elim (ok (mono _ _ (by omega) (by omega) eq))
        apply ih (mid+1) hi (by omega) (by omega) hit pr mono
    · refine ⟨Nat.le_refl _,hit,fun j _ good => ?_⟩
      by_cases hj : j < lo
      · simp [prior j hj] at good
      · omega

/-- Least prefix of triple columns satisfying the run or packing criterion. -/
def firstOffset (p q k : Nat) := lowerBound (fun r => meets p q r k) p 0 p

theorem firstOffset_spec {p q k : Nat} (hp : 2 ≤ p) :
    firstOffset p q k ≤ p ∧ criterion p q (firstOffset p q k) k ∧
      ∀ r, r ≤ p → criterion p q r k → firstOffset p q k ≤ r := by
  let test := fun r => meets p q r k
  have mono (i j : Nat) (le : i ≤ j) (_ : j ≤ p) (h : test i = true) : test j = true := by
    apply (meets_spec hp).mpr
    rcases (meets_spec hp).mp h with ⟨s,run⟩|⟨os,nd,len,isolated⟩
    · exact Or.inl ⟨s,fun t ht => Nat.lt_of_lt_of_le (run t ht) le⟩
    · refine Or.inr ⟨os,nd,len,fun y hy => ?_⟩
      obtain ⟨⟨x,mark,eq⟩,apart⟩ := isolated y hy
      exact ⟨⟨x,Nat.lt_of_lt_of_le mark le,eq⟩,apart⟩
  obtain ⟨bound,hit,least⟩ := lowerBound_spec test p 0 p (by omega) (Nat.zero_le _)
    ((meets_spec hp).mpr (all_marks (by omega))) (by omega) mono
  exact ⟨bound,(meets_spec hp).mp hit,fun r hr h => least r hr ((meets_spec hp).mpr h)⟩

/-- Exact first horizon, for every pair of coprime moduli and every interior size. -/
theorem firstHorizon {p q n k : Nat} (co : Nat.Coprime p q)
    (hpq : p < q) (hk : 3 ≤ k) (hkp : k < p) :
    HasPrimitive p q n k ↔ 2*q + firstOffset p q k ≤ n := by
  obtain ⟨bound,hit,least⟩ := firstOffset_spec (q := q) (k := k) (by omega : 2 ≤ p)
  have iffAt (r : Nat) (hr : r ≤ p) :=
    collision_iff_chords (r := r) co hpq hk (Nat.le_of_lt hkp) hr
  constructor
  · intro h
    by_cases early : n ≤ 2*q
    · have impossible := (iffAt 0 (Nat.zero_le _)).mp (h.mono (by omega))
      exact False.elim (no_marks hk hkp impossible)
    by_cases late : 2*q+p ≤ n
    · omega
    have same : 2*q + (n-2*q) = n := by omega
    have hits := (iffAt (n-2*q) (by omega)).mp (by rwa [same])
    have := least _ (by omega) hits
    omega
  · exact ((iffAt _ bound).mpr hit).mono

end LeanProofs.Research.PrimitiveCRT
