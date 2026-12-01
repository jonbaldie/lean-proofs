import LeanProofs.Results.TripleMoveReachability.BufferedSchedule

namespace LeanProofs.TripleMoves

open BufferSafety

namespace Grid

def orderedState (g : Grid c) (order : List Nat) (t cut i : Nat) : Int :=
  signedRound (g.period i) t (c i) (order.idxOf i < cut)

theorem orderedState_zero_at (g : Grid c) (order : List Nat) (t cut i : Nat) (h : c i = 0) :
    g.orderedState order t cut i = 0 := by simp [orderedState, signedRound, h]

theorem ordered_zero (g : Grid c) (order : List Nat) (cut : Nat) :
    g.orderedState order 0 cut = fun _ => 0 := by
  funext i
  simp [orderedState, signedRound, magnitude_zero _ (g.period_pos i)]

theorem ordered_last (g : Grid c) (order : List Nat) (cut : Nat) :
    g.orderedState order g.last cut = c := by
  funext i
  by_cases h : c i = 0
  · rw [g.orderedState_zero_at order _ _ i h, h]
  · simp only [orderedState, signedRound, g.scale i h, magnitude_end _ _ (g.period_pos i)]
    by_cases hp : 0 < c i
    · simp [hp, Int.natAbs_of_nonneg (by omega : 0 ≤ c i)]
    · have hn : c i < 0 := by omega
      have ha : ((c i).natAbs : Int) = -(c i) := by
        rw [← Int.natAbs_neg (c i), Int.natAbs_of_nonneg (by omega)]
      simp [hp, hn, ha]

private theorem ordered_next (g : Grid c) (hc : Padded n c) (order : List Nat)
    (hmem : ∀ i, i < n → i ∈ order) (t : Nat) :
    g.orderedState order t order.length = g.orderedState order (t + 1) 0 := by
  funext i
  by_cases h : c i = 0
  · simp [g.orderedState_zero_at _ _ _ _ h]
  · have hi : i < n := by
      by_cases hh : i < n
      · exact hh
      · exact False.elim (h (hc _ (.inr (by omega))))
    have hidx := List.idxOf_lt_length_of_mem (hmem i hi)
    have he : magnitude (g.period i) t True = magnitude (g.period i) (↑(t + 1)) False := by
      unfold magnitude
      simp only [ite_true, ite_false, Int.sub_zero, Int.natCast_add]
      congr 1
      omega
    simp [orderedState, signedRound, hidx, he]

private theorem ordered_step (g : Grid c) (hc : Padded n c) (order : List Nat)
    (hnodup : order.Nodup) (hmem : ∀ i ∈ order, i < n)
    {allowed : (Nat → Int) → Prop} (t : Nat) (hsafe : ∀ cut, allowed (g.orderedState order t cut))
    (cut : Nat) (hcut : cut < order.length) :
    Rising allowed n (g.orderedState order t cut) (g.orderedState order t (cut + 1)) := by
  let i := order[cut]
  let p := g.orderedState order t cut
  let q := g.orderedState order t (cut + 1)
  have hi : order.idxOf i = cut := hnodup.idxOf_getElem cut hcut
  have hib := hmem i (List.getElem_mem hcut)
  have heq (j : Nat) (hj : j ≠ i) : q j = p j := by
    have hj' : order.idxOf j ≠ cut := by
      intro h
      have hh : order.idxOf j < order.length := by omega
      have hg := List.getElem_idxOf hh
      exact hj (by simpa [h, i] using hg.symm)
    have he : order.idxOf j < cut + 1 ↔ order.idxOf j < cut := by omega
    simp only [p, q, orderedState, he]
  let a := magnitude (g.period i) t False
  let b := magnitude (g.period i) t True
  let z := c i
  have hpi : p i = if 0 < z then a else if z < 0 then -a else 0 := by
    simp [p, orderedState, signedRound, hi, a, z]
  have hqi : q i = if 0 < z then b else if z < 0 then -b else 0 := by
    simp [q, orderedState, signedRound, hi, b, z]
  have ha : 0 ≤ a := magnitude_nonneg _ _ (g.period_pos i) (by omega) False
  have hstep : q i = p i ∨
      ((q i - p i = 1 ∨ q i - p i = -1) ∧ (q i).natAbs = (p i).natAbs + 1 ∧ c i ≠ 0) := by
    rcases magnitude_step (g.period i) t (g.period_pos i) with h | h
    · exact .inl (by rw [hpi, hqi, show b = a from h])
    · have hh : b = a + 1 := h
      have hab : b.natAbs = a.natAbs + 1 := by
        have := Int.natAbs_of_nonneg ha
        have := Int.natAbs_of_nonneg (a := b) (by omega)
        omega
      rw [hpi, hqi]
      by_cases hp : 0 < z
      · have hzn : c i ≠ 0 := by change z ≠ 0; omega
        simp [hp, hab, hzn, show b - a = 1 by omega]
      · by_cases hn : z < 0
        · have hzn : c i ≠ 0 := by change z ≠ 0; omega
          simp [hp, hn, hab, hzn, show -b - -a = -1 by omega]
        · simp [hp, hn]
  rcases hstep with hs | ⟨hs, hmass, hnz⟩
  · have he : q = p := funext fun j => by by_cases h : j = i <;> simp [h, hs, heq]
    change Rising allowed n p q
    rw [he]
    exact ⟨0, .refl (hsafe cut), by omega⟩
  · have hlo : 2 ≤ i := by
      by_cases h : 2 ≤ i
      · exact h
      · exact False.elim (hnz (hc i (.inl (by omega))))
    refine ⟨1, .step (hsafe cut) hlo hib hs ?_ (.refl (hsafe _)), ?_⟩
    · intro j
      change q j = p j + impulse i (q i - p i) j
      by_cases h : j = i
      · subst j
        simp [impulse] <;> omega
      · simp [impulse, h, heq j h]
    · have hsum := mass_update (n := n) (p := q) (q := p) (site := i) hib heq
      change mass p n + 1 = mass q n
      omega

theorem ordered_schedule (g : Grid c) (hc : Padded n c) (order : List Nat)
    (hnodup : order.Nodup) (hmem : ∀ i, i ∈ order ↔ i < n)
    (allowed : (Nat → Int) → Prop)
    (hsafe : ∀ t, t ≤ g.last → ∀ cut, allowed (g.orderedState order t cut)) :
    CoeffPath allowed n (mass c n) (fun _ => 0) c := by
  have sweep (t : Nat) (ht : t ≤ g.last) : ∀ cut, cut ≤ order.length →
      Rising allowed n (g.orderedState order t 0) (g.orderedState order t cut) := by
    intro cut
    induction cut with
    | zero => exact fun _ => ⟨0, .refl (hsafe t ht 0), by omega⟩
    | succ cut ih =>
      intro hcut
      exact (ih (by omega)).append (g.ordered_step hc order hnodup (fun i => (hmem i).mp)
        t (hsafe t ht) cut (by omega))
  have reach : ∀ t, t ≤ g.last → Rising allowed n
      (g.orderedState order 0 0) (g.orderedState order t 0) := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨0, .refl (hsafe 0 (by omega) 0), by omega⟩
    | succ t ih =>
      intro ht
      have h := sweep t (by omega) order.length (Nat.le_refl _)
      rw [g.ordered_next hc order (fun i => (hmem i).mpr) t] at h
      exact (ih (by omega)).append h
  have h := reach g.last (Nat.le_refl _)
  rw [g.ordered_zero, g.ordered_last] at h
  obtain ⟨k, hpath, hk⟩ := h
  have he : k = mass c n := by simpa using hk
  simpa [he] using hpath

end Grid
end LeanProofs.TripleMoves
