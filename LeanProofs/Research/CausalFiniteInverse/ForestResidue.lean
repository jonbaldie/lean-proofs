import LeanProofs.Research.CausalFiniteInverse.Transfers

namespace LeanProofs.Research.CausalFiniteInverse

inductive ForestPeeling (G : TransferGraph n m) : (Nat → Prop) → Prop where
  | empty : ForestPeeling G (fun _ => False)
  | extend {T : Nat → Prop} {e v : Nat} :
      ForestPeeling G T → e < m → ¬ T e →
      (G.column e v = 1 ∨ G.column e v = -1) →
      (∀ j < m, T j → G.column j v = 0) →
      ForestPeeling G (fun j => j = e ∨ T j)

private theorem partialSum_dvd (q : Int) (f : Nat → Int) (m : Nat)
    (h : ∀ j < m, q ∣ f j) : q ∣ partialSum f m := by
  induction m with
  | zero => exact ⟨0, by simp [partialSum]⟩
  | succ m ih => exact Int.dvd_add (ih (fun j hj => h j (by omega))) (h m (by omega))

private theorem partialSum_pulse (e m : Nat) (a : Int) :
    partialSum (fun j => if j = e then a else 0) m = if e < m then a else 0 := by
  induction m with
  | zero => simp [partialSum]
  | succ m ih =>
    rw [partialSum, ih]
    by_cases he : m = e
    · subst m
      simp
    · by_cases h : e < m
      · simp [he, h, show e < m+1 by omega]
      · simp [he, h, show ¬e < m+1 by omega]

private theorem partialSum_sub (f g : Nat → Int) (m : Nat) :
    partialSum (fun j => f j - g j) m = partialSum f m - partialSum g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [partialSum, ih, partialSum, partialSum]
    omega

theorem ForestPeeling.modular_kernel {G : TransferGraph n m} {T : Nat → Prop}
    (hT : ForestPeeling G T) (q : Int) (d : Nat → Int)
    (hout : ∀ e < m, ¬ T e → q ∣ d e) (hbal : ∀ v, q ∣ G.balance d v) :
    ∀ e < m, q ∣ d e := by
  induction hT with
  | empty => exact fun e he => hout e he (fun h => h)
  | @extend T e v _ he hn hsign hleaf ih =>
    have hrest (j : Nat) (hj : j < m) :
        q ∣ G.column j v * d j - if j = e then G.column e v * d e else 0 := by
      by_cases hj' : j = e
      · subst j
        simp
      · by_cases hjt : T j
        · simp [hj', hleaf j hj hjt]
        · have hh := hout j hj (fun h => h.elim hj' hjt)
          obtain ⟨k, hk⟩ := hh
          refine ⟨G.column j v * k, ?_⟩
          simp only [hj', ite_false, Int.sub_zero, hk, ← Int.mul_assoc]
          rw [Int.mul_comm (G.column j v) q]
    have hd := partialSum_dvd q
      (fun j => G.column j v * d j - if j = e then G.column e v * d e else 0) m hrest
    rw [partialSum_sub, partialSum_pulse, ite_eq_left he] at hd
    change q ∣ G.balance d v - G.column e v * d e at hd
    have hm := (Int.dvd_iff_dvd_of_dvd_sub hd).mp (hbal v)
    have hed : q ∣ d e := by
      rcases hsign with hp | hm'
      · simpa [hp] using hm
      · simpa [hm'] using hm
    apply ih
    intro j hj hjt
    by_cases hh : j = e
    · simpa [hh] using hed
    · exact hout j hj (fun h => h.elim hh hjt)

theorem ForestPeeling.residue_unique {G : TransferGraph n m} {T : Nat → Prop}
    (hT : ForestPeeling G T) (q : Int) (r s : Nat → Int)
    (hr : ∀ e < m, 0 ≤ r e ∧ r e < q) (hs : ∀ e < m, 0 ≤ s e ∧ s e < q)
    (hout : ∀ e < m, ¬ T e → r e = 0 ∧ s e = 0)
    (hb : ∀ v, q ∣ G.balance r v - G.balance s v) : ∀ e < m, r e = s e := by
  have hzero := hT.modular_kernel q (fun e => r e - s e) (by
    intro e he hn
    simp [(hout e he hn).1, (hout e he hn).2]) (by
    intro v
    have h := G.balance_add_scaled r s (-1) v
    simp only [Int.neg_mul, Int.one_mul, ← Int.sub_eq_add_neg] at h
    rw [h]
    exact hb v)
  intro e he
  have h := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd (hzero e he))
  rwa [Int.emod_eq_of_lt (hr e he).1 (hr e he).2,
    Int.emod_eq_of_lt (hs e he).1 (hs e he).2] at h

end LeanProofs.Research.CausalFiniteInverse
