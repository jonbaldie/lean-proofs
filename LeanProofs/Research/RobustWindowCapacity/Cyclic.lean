import LeanProofs.Research.RobustWindowCapacity.Proof
import LeanProofs.Research.RobustWindowCapacity.Kernel

namespace LeanProofs.Research.RobustWindowCapacity.Cyclic

open Transfer

def blocks : Nat → List (List Bool)
  | 0 => [[]]
  | w + 1 => (blocks w).map (false :: ·) ++ (blocks w).map (true :: ·)

theorem mem_blocks {w : Nat} {a : List Bool} : a ∈ blocks w ↔ a.length = w := by
  induction w generalizing a with
  | zero => cases a <;> simp [blocks]
  | succ w ih => cases a with
    | nil => simp [blocks]
    | cons b as => cases b <;> simp [blocks, ih]

theorem blocks_nodup (w : Nat) : (blocks w).Nodup := by
  induction w with
  | zero => simp [blocks]
  | succ w ih =>
    rw [blocks, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · simpa [List.Nodup, List.pairwise_map] using ih
    · simpa [List.Nodup, List.pairwise_map] using ih
    · simp

def mixed (a b : List Bool) (i : Nat) : Nat := flags (a.drop i) + flags (b.take i)

def allowed (w r : Nat) (a b : List Bool) : Bool :=
  a.length == w && b.length == w && (List.range (w+1)).all (fun i => decide (mixed a b i ≤ r))

theorem allowed_iff {w r : Nat} {a b : List Bool} :
    allowed w r a b = true ↔ a.length = w ∧ b.length = w ∧ ∀ i ≤ w, mixed a b i ≤ r := by
  simp [allowed, List.all_eq_true, Nat.lt_succ_iff, and_assoc]

def cost (w r : Nat) (a b : List Bool) : Nat :=
  ((List.range w).map (fun i => r - mixed a b i)).sum

theorem mixed_self (a : List Bool) (i : Nat) : mixed a a i = flags a := by
  have h := flags_append (a.take i) (a.drop i)
  rw [List.take_append_drop] at h
  simpa [mixed, Nat.add_comm] using h.symm

theorem mixed_start (a b : List Bool) : mixed a b 0 = flags a := by
  simp [mixed, flags]

theorem mixed_end {a b : List Bool} {w : Nat} (ha : a.length = w) (hb : b.length = w) :
    mixed a b w = flags b := by
  simp [mixed, ha, hb, List.drop_of_length_le, List.take_of_length_le, flags]

theorem cost_zero_iff {w r : Nat} {a b : List Bool} (h : allowed w r a b = true) :
    cost w r a b = 0 ↔ ∀ i < w, mixed a b i = r := by
  have hn := (allowed_iff.mp h).2.2
  unfold cost
  rw [List.sum_eq_zero_iff_forall_eq_nat]
  simp only [List.mem_map, List.mem_range]
  constructor
  · intro hz i hi
    have hh := hz _ ⟨i, hi, rfl⟩
    have := hn i (by omega)
    omega
  · intro hz x hx
    obtain ⟨i, hi, rfl⟩ := hx
    simp [hz i hi]

theorem zero_source {w r : Nat} {a b : List Bool} (hw : 0 < w)
    (h : allowed w r a b = true) (hc : cost w r a b = 0) : flags a = r := by
  simpa only [mixed_start] using (cost_zero_iff h).mp hc 0 hw

theorem zero_self {w r : Nat} {a : List Bool} (ha : a.length = w) (hr : flags a = r) :
    allowed w r a a = true ∧ cost w r a a = 0 := by
  have hv : allowed w r a a = true := allowed_iff.mpr ⟨ha, ha, by simp [mixed_self, hr]⟩
  exact ⟨hv, (cost_zero_iff hv).mpr (by simp [mixed_self, hr])⟩

theorem mixed_next {a b : List Bool} {i : Nat} (ha : i < a.length) (hb : i < b.length) :
    mixed a b (i+1) + flags [a[i]] = mixed a b i + flags [b[i]] := by
  have hd := List.drop_eq_getElem_cons ha
  have ht := List.take_succ_eq_append_getElem hb
  unfold mixed
  rw [ht, flags_append, hd]
  simp only [flags]
  omega

theorem zero_to_saturated {w r : Nat} {a b : List Bool}
    (h : allowed w r a b = true) (hc : cost w r a b = 0) (hb : flags b = r) : a = b := by
  rcases allowed_iff.mp h with ⟨hal, hbl, _⟩
  apply List.ext_getElem (hal.trans hbl.symm)
  intro i hi hj
  have hstep := mixed_next hi hj
  have hleft := (cost_zero_iff h).mp hc i (by omega)
  have hright : mixed a b (i+1) = r := by
    by_cases hlt : i+1 < w
    · exact (cost_zero_iff h).mp hc _ hlt
    · rw [show i+1 = w by omega, mixed_end hal hbl, hb]
  rw [hleft, hright] at hstep
  cases hia : a[i] <;> cases hib : b[i] <;> simp [flags, hia, hib] at hstep ⊢

def kernel (w r : Nat) : Kernel (List Bool) := ⟨blocks w, allowed w r, cost w r⟩

theorem coefficient_zero_empty {w r : Nat} {a : List Bool} (hw : 0 < w) (ha : flags a ≠ r)
    (x : State (List Bool)) : (kernel w r).coefficient 0 x a = 0 := by
  calc
    _ = sumOver (blocks w) (fun _ => 0) := by
      apply sumOver_congr
      intro b _
      split
      · rename_i he
        simp [kernel] at he
        exact False.elim (ha (zero_source hw he.1 he.2))
      · rfl
    _ = _ := sumOver_zero _

theorem zero_idempotent {w r : Nat} (hw : 0 < w) (x : State (List Bool)) :
    (kernel w r).coefficient 0 ((kernel w r).coefficient 0 x) = (kernel w r).coefficient 0 x := by
  funext a
  by_cases ha : flags a = r
  · by_cases hl : a ∈ blocks w
    · calc
        _ = sumOver (blocks w) (fun b => if b = a then (kernel w r).coefficient 0 x b else 0) := by
          apply sumOver_congr
          intro b _
          by_cases he : b = a
          · subst b
            have hh := zero_self (mem_blocks.mp hl) ha
            simp [kernel, hh.1, hh.2]
          · simp only [ite_eq_right he]
            split
            · rename_i h
              simp [kernel] at h
              have hn : flags b ≠ r := fun hs => he (zero_to_saturated h.1 h.2 hs).symm
              exact coefficient_zero_empty hw hn x
            · rfl
        _ = _ := (sumOver_single (blocks_nodup w) _ _).trans (by split <;> simp_all)
    · have hz (y : State (List Bool)) : (kernel w r).coefficient 0 y a = 0 := by
        calc
          _ = sumOver (blocks w) (fun _ => 0) := by
            apply sumOver_congr
            intro b _
            split
            · rename_i h
              simp [kernel] at h
              exact False.elim (hl (mem_blocks.mpr (allowed_iff.mp h.1).1))
            · rfl
          _ = _ := sumOver_zero _
      rw [hz, hz]
  · rw [coefficient_zero_empty hw ha, coefficient_zero_empty hw ha]

def count (w r D k : Nat) : Int := (kernel w r).closedCount (w*D) k

def leading (w r D : Nat) : Int := (kernel w r).projectedTrace (w*D)

theorem fixed_deficit_differences {w : Nat} (hw : 0 < w) (r D k : Nat) (hk : w*D < k) :
    difference (count w r D) (w*D+1) k = 0 ∧
    difference (count w r D) (w*D) k = leading w r D :=
  (kernel w r).closed_differences (zero_idempotent hw) _ _ hk

end LeanProofs.Research.RobustWindowCapacity.Cyclic
