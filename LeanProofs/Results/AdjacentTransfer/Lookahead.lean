import LeanProofs.Results.AdjacentTransfer.Projection

namespace LeanProofs.AdjacentTransfer

private def sweep (w : Nat → Nat) (req : Nat → Request) (n p : Nat) (x : Int) :
    Nat → Nat → Int
  | 0, _ => x
  | m + 1, t => if t < n ∧ p < w t then (req t).project (sweep w req n p x m (t+1)) else x

def lookahead (w : Nat → Nat) (h n : Nat) (req : Nat → Request) : Nat → Int
  | 0 => 0
  | t + 1 => (req t).project (sweep w req n (w t) (lookahead w h n req t) h (t+1))

theorem lookahead_valid (w : Nat → Nat) (h n : Nat) : Valid (lookahead w h n) n := by
  intro req _
  exact ⟨rfl, fun t _ => (req t).project_allows _⟩

private theorem sweep_congr (w : Nat → Nat) (req req' : Nat → Request) (n p : Nat) (x : Int)
    (m t : Nat) (he : ∀ k < n, t ≤ k → k < t + m → req k = req' k) :
    sweep w req n p x m t = sweep w req' n p x m t := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih =>
    by_cases ht : t < n ∧ p < w t
    · simp only [sweep, ht, he t ht.1 (by omega) (by omega)]
      rw [ih (t+1) (fun k hn htk hkt => he k hn (by omega) (by omega))]
    · simp [sweep, ht]

theorem lookahead_preview (w : Nat → Nat) (h n : Nat) : Preview (lookahead w h n) h n := by
  intro t ht req req' _ he
  induction t with
  | zero =>
    change (req 0).project (sweep w req n (w 0) 0 h 1) =
      (req' 0).project (sweep w req' n (w 0) 0 h 1)
    rw [he 0 ht (by omega), sweep_congr w req req' _ _ _ _ _ (fun k hk _ hkh => he k hk (by omega))]
  | succ t ih =>
    change (req (t+1)).project (sweep w req n (w (t+1)) (lookahead w h n req (t+1)) h (t+2)) =
      (req' (t+1)).project (sweep w req' n (w (t+1)) (lookahead w h n req' (t+1)) h (t+2))
    rw [he _ ht (by omega), ih (by omega) (fun k hk hkt => he k hk (by omega)),
      sweep_congr w req req' _ _ _ _ _ (fun k hk _ hkh => he k hk (by omega))]

private def bit (z l : Int) : Int := if l ≤ z then 1 else 0

private def force (r : Request) (l : Int) : Option Int :=
  if r.hi < l then some 0 else if l ≤ r.lo then some 1 else none

private theorem bit_of_fits (r : Request) (l x b : Int) (hf : force r l = some b)
    (hx : r.allows x) : bit x l = b := by
  obtain ⟨hlo, hhi⟩ := hx
  unfold force at hf
  split at hf
  · rename_i hh
    simp [bit, show ¬l ≤ x by omega] at *; omega
  · split at hf
    · rename_i hl
      simp [bit, show l ≤ x by omega] at *; omega
    · contradiction

private theorem free_project (r : Request) (l x : Int) (hf : force r l = none) :
    bit (r.project x) l = bit x l := by
  unfold force at hf
  split at hf
  · contradiction
  · rename_i hh
    split at hf
    · contradiction
    · rename_i hl
      unfold bit Request.project
      by_cases h : l ≤ x <;> simp [h, show (l ≤ max r.lo (min r.hi x)) ↔ l ≤ x by omega]

private def Eligible (w : Nat → Nat) (t i h : Nat) : Prop :=
  i ≤ t + h ∧ ∀ k, t < k → k ≤ i → w t < w k

private theorem sweep_bit (w : Nat → Nat) (req : Nat → Request) (n p m t i : Nat) (x l b : Int)
    (hti : t ≤ i) (hin : i < n) (hf : force (req i) l = some b)
    (hfree : ∀ k, t ≤ k → k < i → force (req k) l = none) :
    let E := i < t + m ∧ ∀ k, t ≤ k → k ≤ i → p < w k
    (E → bit (sweep w req n p x m t) l = b) ∧
    (¬E → bit (sweep w req n p x m t) l = bit x l) := by
  induction m generalizing t with
  | zero =>
    exact ⟨fun h => False.elim (by have := h.1; omega), fun _ => rfl⟩
  | succ m ih =>
    dsimp
    by_cases hp : p < w t
    · have hg : t < n ∧ p < w t := ⟨by omega, hp⟩
      rw [sweep, ite_eq_left hg]
      by_cases he : t = i
      · subst i
        have ht : t < t + (m + 1) ∧ ∀ k, t ≤ k → k ≤ t → p < w k :=
          ⟨by omega, fun k h₁ h₂ => by
            have he : k = t := by omega
            simpa [he] using hp⟩
        exact ⟨fun _ => bit_of_fits _ _ _ _ hf (Request.project_allows _ _), fun h => False.elim (h ht)⟩
      · rw [free_project _ _ _ (hfree t (by omega) (by omega))]
        obtain ⟨hyes, hno⟩ := ih (t+1) (by omega) (fun k htk hki => hfree k (by omega) hki)
        constructor
        · rintro ⟨hl, hw⟩
          exact hyes ⟨by omega, fun k hk hki => hw k (by omega) hki⟩
        · intro hbad
          apply hno
          rintro ⟨hl, hw⟩
          apply hbad
          refine ⟨by omega, fun k htk hki => ?_⟩
          by_cases heq : k = t
          · simpa [heq] using hp
          · exact hw k (by omega) hki
    · have hg : ¬(t < n ∧ p < w t) := fun H => hp H.2
      rw [sweep, ite_eq_right hg]
      exact ⟨fun H => False.elim (hp (H.2 t (by omega) hti)), fun _ => rfl⟩

private theorem update_to_force (w : Nat → Nat) (h n : Nat) (req : Nat → Request) (l b : Int)
    (t i : Nat) (hti : t ≤ i) (hin : i < n) (hf : force (req i) l = some b)
    (hfree : ∀ k, t ≤ k → k < i → force (req k) l = none) :
    let B := fun u => bit (lookahead w h n req u) l
    (Eligible w t i h → B (t+1) = b) ∧ (¬ Eligible w t i h → B (t+1) = B t) := by
  by_cases he : t = i
  · subst i
    refine ⟨fun _ => bit_of_fits (req t) _ _ _ hf (Request.project_allows _ _), ?_⟩
    intro H
    exact False.elim (H ⟨by omega, fun k h₁ h₂ => by omega⟩)
  · change (Eligible w t i h → bit ((req t).project
      (sweep w req n (w t) (lookahead w h n req t) h (t+1))) l = b) ∧ _
    have E : (i < t+1+h ∧ ∀ k, t+1 ≤ k → k ≤ i → w t < w k) ↔ Eligible w t i h := by
      unfold Eligible
      constructor <;> rintro ⟨hi, hp⟩ <;> exact ⟨by omega, fun k hk hi => hp k (by omega) hi⟩
    have hs := sweep_bit w req n (w t) h (t+1) i (lookahead w h n req t) l b (by omega) hin hf
      (fun k hk hki => hfree k (by omega) hki)
    have hfr := hfree t (by omega) (by omega)
    constructor
    · intro H
      rw [free_project _ _ _ hfr]
      exact hs.1 (E.mpr H)
    · intro H
      change bit ((req t).project (sweep w req n (w t) (lookahead w h n req t) h (t+1))) l = _
      rw [free_project _ _ _ hfr]
      exact hs.2 (fun H' => H (E.mp H'))

private theorem latest_min (w : Nat → Nat) (L i : Nat) (hLi : L ≤ i) :
    ∃ s, L ≤ s ∧ s ≤ i ∧ (∀ k, L ≤ k → k ≤ i → w s ≤ w k) ∧
      ∀ k, s < k → k ≤ i → w s < w k := by
  induction i with
  | zero =>
    refine ⟨0, hLi, by omega, fun k _ hk => ?_, fun k _ _ => by omega⟩
    have he : k = 0 := by omega
    simp [he]
  | succ i ih =>
    by_cases hl : L ≤ i
    · obtain ⟨s, hs, hsi, hmin, hlast⟩ := ih hl
      by_cases h : w (i+1) ≤ w s
      · refine ⟨i+1, hLi, by omega, fun k hk hki => ?_, fun k _ _ => by omega⟩
        by_cases he : k = i+1
        · simp [he]
        · exact Nat.le_trans h (hmin k hk (by omega))
      · refine ⟨s, hs, by omega, fun k hk hki => ?_, fun k hsk hki => ?_⟩
        · by_cases he : k = i+1
          · rw [he]; omega
          · exact hmin k hk (by omega)
        · by_cases he : k = i+1
          · rw [he]; omega
          · exact hlast k hsk (by omega)
    · have he : L = i+1 := by omega
      subst L
      refine ⟨i+1, by omega, by omega, fun k h₁ h₂ => ?_, fun k _ _ => by omega⟩
      have he : k = i+1 := by omega
      simp [he]

private theorem block_state (w : Nat → Nat) (h n : Nat) (req : Nat → Request) (l b : Int)
    (j i s : Nat) (hji : j ≤ i) (hin : i < n) (hf : force (req i) l = some b)
    (hfree : ∀ k, j ≤ k → k < i → force (req k) l = none)
    (hs : max j (i-h) ≤ s) (hsi : s ≤ i)
    (hm : ∀ k, max j (i-h) ≤ k → k ≤ i → w s ≤ w k)
    (hl : ∀ k, s < k → k ≤ i → w s < w k) :
    let B := fun u => bit (lookahead w h n req u) l
    ∀ u, j ≤ u → u ≤ i+1 → B u = if s < u then b else B j := by
  dsimp
  intro u hju hui
  induction u with
  | zero =>
    have hj0 : j = 0 := by omega
    simp [hj0]
  | succ u ih =>
    by_cases hju' : j ≤ u
    · have hprev := ih hju' (by omega)
      obtain ⟨hon, hoff⟩ := update_to_force w h n req l b u i (by omega) hin hf
        (fun k huk hki => hfree k (by omega) hki)
      change Eligible w u i h → bit (lookahead w h n req (u+1)) l = b at hon
      change ¬Eligible w u i h → bit (lookahead w h n req (u+1)) l =
        bit (lookahead w h n req u) l at hoff
      rcases Nat.lt_trichotomy u s with hlt | he | hgt
      · have hbad : ¬ Eligible w u i h := by
          rintro ⟨hview, hprice⟩
          have h₁ := hm u (by omega) (by omega)
          have h₂ := hprice s hlt hsi
          omega
        rw [hoff hbad, hprev]
        simp [show ¬s < u by omega, show ¬s < u+1 by omega]
      · have hi' : Eligible w u i h := by subst u; exact ⟨by omega, hl⟩
        rw [hon hi']
        simp [show s < u+1 by omega]
      · by_cases hg : Eligible w u i h
        · rw [hon hg]; simp [show s < u+1 by omega]
        · rw [hoff hg, hprev]; simp [hgt, show s < u+1 by omega]
    · have : u+1 = j := by omega
      have hsj : j ≤ s := by omega
      simp [this, show ¬s < j by omega]

private theorem cost_single (w : Nat → Nat) (B : Nat → Int) (j i s : Nat) (d : Nat)
    (hji : j ≤ i) (hjs : j ≤ s)
    (hsteps : ∀ t, j ≤ t → t < i → (B (t+1) - B t).natAbs = if t = s then d else 0) :
    cost w B i = cost w B j + if s < i then w s * d else 0 := by
  induction i with
  | zero =>
    have hj0 : j = 0 := by omega
    simp [hj0]
  | succ i ih =>
    by_cases hj : j ≤ i
    · rw [cost, ih hj (fun t h₁ h₂ => hsteps t h₁ (by omega)), hsteps i hj (by omega)]
      rcases Nat.lt_trichotomy s i with h | h | h
      · simp [h, show s < i+1 by omega, show i ≠ s by omega]
      · subst s; simp
      · simp [show ¬s < i by omega, show ¬s < i+1 by omega, show i ≠ s by omega]
    · have : i+1 = j := by omega
      rw [this]
      simp [show ¬s < j by omega]

private theorem time_mono (w : Nat → Nat) (B : Nat → Int) (j i : Nat) (hji : j ≤ i) :
    cost w B j ≤ cost w B i := by
  induction i with
  | zero =>
    have hj0 : j = 0 := by omega
    simp [hj0]
  | succ i ih =>
    by_cases h : j ≤ i
    · have := ih h
      simp only [cost]; omega
    · have : j = i+1 := by omega
      simp [this]

private theorem previous_force (f : Nat → Option Int) (i : Nat) :
    ∃ j, j ≤ i ∧ (j = 0 ∨ ∃ k b, j = k+1 ∧ f k = some b) ∧
      ∀ k, j ≤ k → k < i → f k = none := by
  induction i with
  | zero => exact ⟨0, by omega, Or.inl rfl, fun k _ _ => by omega⟩
  | succ i ih =>
    cases he : f i with
    | some b => exact ⟨i+1, by omega, Or.inr ⟨i, b, rfl, he⟩, fun k _ _ => by omega⟩
    | none =>
      obtain ⟨j, hj, hbefore, hfree⟩ := ih
      refine ⟨j, by omega, hbefore, fun k hjk hki => ?_⟩
      by_cases h : k = i
      · simpa [h] using he
      · exact hfree k hjk (by omega)

private theorem bit_distance (x y l : Int) :
    (bit x l - bit y l).natAbs = if bit x l = bit y l then 0 else 1 := by
  unfold bit
  by_cases hx : l ≤ x <;> by_cases hy : l ≤ y <;> simp [hx, hy]

private theorem forced_last (r : Request) (l : Int) (hr : r.radius = 0) : ∃ b, force r l = some b := by
  by_cases hl : r.center < l
  · exact ⟨0, by simp [force, Request.hi, hr, hl]⟩
  · exact ⟨1, by simp [force, Request.hi, Request.lo, hr, hl, show l ≤ r.center by omega]⟩

private theorem bit_bound (w : Nat → Nat) (h n p q : Nat) (req : Nat → Request)
    (x : Nat → Int) (l : Int) (hb : WindowBound w h p q n) (hx : Fits req x n)
    (hfinal : (req (n-1)).radius = 0) :
    q * cost w (fun t => bit (lookahead w h n req t) l) n ≤ p * cost w (fun t => bit (x t) l) n := by
  let B := fun t => bit (lookahead w h n req t) l
  let C := fun t => bit (x t) l
  change q * cost w B n ≤ p * cost w C n
  have hfB : Fits req (lookahead w h n req) n := lookahead_valid w h n req hfinal
  have all : ∀ e, e ≤ n → (e = 0 ∨ ∃ i b, e = i+1 ∧ force (req i) l = some b) →
      q * cost w B e ≤ p * cost w C e := by
    intro e
    induction e using Nat.strongRecOn with
    | ind e ih =>
      intro hen hforce
      rcases hforce with hz | ⟨i, b, rfl, hfi⟩
      · simp [hz, cost]
      have hin : i < n := by omega
      obtain ⟨j, hji, hj, hfree⟩ := previous_force (fun k => force (req k) l) i
      have hprefix := ih j (by omega) (by omega) hj
      obtain ⟨s, hls, hsi, hmin, hlast⟩ := latest_min w (max j (i-h)) i (by omega)
      have hstate := block_state w h n req l b j i s hji hin hfi hfree hls hsi hmin hlast
      change ∀ u, j ≤ u → u ≤ i+1 → B u = if s < u then b else B j at hstate
      have hjbit : C j = B j := by
        rcases hj with hz | ⟨k, b', rfl, hk⟩
        · simp only [hz, C, B, hx.1, lookahead]
        · exact (bit_of_fits _ _ _ _ hk (hx.2 k (by omega))).trans
            (bit_of_fits _ _ _ _ hk (hfB.2 k (by omega))).symm
      have hibit : C (i+1) = b := bit_of_fits _ _ _ _ hfi (hx.2 i hin)
      have hbitB : B (i+1) = b := bit_of_fits _ _ _ _ hfi (hfB.2 i hin)
      have hsteps : ∀ t, j ≤ t → t < i+1 →
          (B (t+1) - B t).natAbs = if t = s then (b - B j).natAbs else 0 := by
        intro t hjt hti
        rw [hstate (t+1) (by omega) (by omega), hstate t hjt (by omega)]
        rcases Nat.lt_trichotomy t s with hlt | he | hgt
        · simp [show ¬s < t+1 by omega, show ¬s < t by omega, show t ≠ s by omega]
        · subst t; simp
        · simp [show s < t+1 by omega, hgt, show t ≠ s by omega]
      have hc := cost_single w B j (i+1) s _ (by omega) (by omega) hsteps
      simp only [show s < i+1 by omega, ite_true] at hc
      by_cases he : b = B j
      · simp [he] at hc
        rw [hc]
        exact Nat.le_trans hprefix (Nat.mul_le_mul_left p (time_mono w C j (i+1) (by omega)))
      · have hdiff : (b - B j).natAbs = 1 := by
          rw [← hbitB]
          have hne : B (i+1) ≠ B j := by rwa [hbitB]
          exact (bit_distance _ _ _).trans (ite_eq_right hne)
        obtain ⟨k, hjk, hki, hk⟩ := path_change_exists C j (i+1) (by omega) (by
          intro H; exact he (hibit.symm.trans (H.symm.trans hjbit)))
        have hkcost : (C (k+1) - C k).natAbs = 1 := (bit_distance _ _ _).trans (ite_eq_right hk)
        have hcLo := time_mono w C j k hjk
        have hcHi := time_mono w C (k+1) (i+1) (by omega)
        change cost w C k + w k * (C (k+1) - C k).natAbs ≤ cost w C (i+1) at hcHi
        rw [hkcost, Nat.mul_one] at hcHi
        obtain ⟨d, hd, hdi, hprice⟩ := hb k i (by omega) hin
        have hsprice := Nat.mul_le_mul_left q (hmin d (by omega) hdi)
        have hmul := Nat.mul_le_mul_left p (show cost w C j + w k ≤ cost w C (i+1) by omega)
        rw [Nat.mul_add] at hmul
        rw [hc, hdiff, Nat.mul_one, Nat.mul_add]
        omega
  apply all n (by omega)
  cases n with
  | zero => exact Or.inl rfl
  | succ n =>
    obtain ⟨b, hb⟩ := forced_last (req n) l (by simpa using hfinal)
    exact Or.inr ⟨n, b, rfl, hb⟩

private def sumNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumNat f n + f n

private theorem sum_congr (f g : Nat → Nat) (n : Nat) (h : ∀ k < n, f k = g k) :
    sumNat f n = sumNat g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumNat, h n (by omega), ih (fun k hk => h k (by omega))]

private theorem sum_mono (f g : Nat → Nat) (n : Nat) (h : ∀ k < n, f k ≤ g k) :
    sumNat f n ≤ sumNat g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    exact Nat.add_le_add (ih (fun k hk => h k (by omega))) (h n (by omega))

private theorem sum_add (f g : Nat → Nat) (n : Nat) :
    sumNat (fun k => f k + g k) n = sumNat f n + sumNat g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumNat, ih]; omega

private theorem sum_mul (r : Nat) (f : Nat → Nat) (n : Nat) :
    sumNat (fun k => r * f k) n = r * sumNat f n := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => simp [sumNat, ih, Nat.mul_add]

private theorem indicator_sum (c m : Nat) : sumNat (fun k => if k < c then 1 else 0) m = min c m := by
  induction m with
  | zero => simp [sumNat]
  | succ m ih =>
    simp only [sumNat, ih]
    by_cases h : m < c <;> simp [h] <;> omega

private theorem bit_coarea_ordered (x y : Int) (M : Nat)
    (hxy : x ≤ y) (hx : -(M : Int) ≤ x) (hy : y ≤ (M : Int)) :
    sumNat (fun k => (bit y ((k : Int)+1-M) - bit x ((k : Int)+1-M)).natAbs) (2*M) =
      (y-x).natAbs := by
  let a := (x+(M : Int)).toNat
  let b := (y+(M : Int)).toNat
  have ha : (a : Int) = x + M := Int.toNat_of_nonneg (by omega)
  have hb : (b : Int) = y + M := Int.toNat_of_nonneg (by omega)
  let f := fun k : Nat => if k < a then 1 else 0
  let g := fun k : Nat => if k < b then 1 else 0
  let d := fun k : Nat => (bit y ((k : Int)+1-M) - bit x ((k : Int)+1-M)).natAbs
  change sumNat d (2*M) = _
  have hs : sumNat (fun k => f k + d k) (2*M) = sumNat g (2*M) := by
    apply sum_congr
    intro k _
    have he₁ : (k : Int)+1-M ≤ x ↔ k < a := by omega
    have he₂ : (k : Int)+1-M ≤ y ↔ k < b := by omega
    dsimp [f, d, g, bit]
    by_cases hkx : k < a <;> by_cases hky : k < b <;> simp [he₁, he₂, hkx, hky] <;> omega
  rw [sum_add, show sumNat f (2*M) = min a (2*M) from indicator_sum _ _,
    show sumNat g (2*M) = min b (2*M) from indicator_sum _ _] at hs
  have hc := Int.natAbs_of_nonneg (show 0 ≤ y-x by omega)
  omega

private theorem bit_coarea (x y : Int) (M : Nat)
    (hx : -(M : Int) ≤ x ∧ x ≤ (M : Int)) (hy : -(M : Int) ≤ y ∧ y ≤ (M : Int)) :
    sumNat (fun k => (bit y ((k : Int)+1-M) - bit x ((k : Int)+1-M)).natAbs) (2*M) =
      (y-x).natAbs := by
  by_cases h : x ≤ y
  · exact bit_coarea_ordered x y M h hx.1 hy.2
  · have hswap (a b : Int) : (a-b).natAbs = (b-a).natAbs := by
      rw [← Int.natAbs_neg (a-b), show -(a-b) = b-a by omega]
    calc
      _ = sumNat (fun k => (bit x ((k : Int)+1-M) - bit y ((k : Int)+1-M)).natAbs) (2*M) :=
        sum_congr _ _ _ (fun k _ => hswap _ _)
      _ = (x-y).natAbs := bit_coarea_ordered y x M (by omega) hy.1 hx.2
      _ = _ := hswap _ _

private theorem cost_coarea (w : Nat → Nat) (x : Nat → Int) (M n : Nat)
    (hb : ∀ t ≤ n, -(M : Int) ≤ x t ∧ x t ≤ (M : Int)) :
    sumNat (fun k => cost w (fun t => bit (x t) ((k : Int)+1-M)) n) (2*M) = cost w x n := by
  induction n with
  | zero =>
    exact (sum_mul 0 (fun _ => 0) (2*M)).trans (by simp [cost])
  | succ n ih =>
    change sumNat (fun k => cost w (fun t => bit (x t) ((k : Int)+1-M)) n +
      w n * (bit (x (n+1)) ((k : Int)+1-M) - bit (x n) ((k : Int)+1-M)).natAbs) (2*M) = _
    rw [sum_add, sum_mul, ih (fun t ht => hb t (by omega)), bit_coarea _ _ _ (hb n (by omega)) (hb (n+1) (by omega))]
    rfl

private theorem path_bounds (x y : Nat → Int) (n : Nat) :
    ∃ M : Nat, ∀ t ≤ n, (x t).natAbs ≤ M ∧ (y t).natAbs ≤ M := by
  induction n with
  | zero =>
    refine ⟨max (x 0).natAbs (y 0).natAbs, fun t ht => ?_⟩
    have he : t = 0 := by omega
    rw [he]; omega
  | succ n ih =>
    obtain ⟨M, hm⟩ := ih
    refine ⟨max M (max (x (n+1)).natAbs (y (n+1)).natAbs), fun t ht => ?_⟩
    by_cases he : t = n+1
    · rw [he]; omega
    · have := hm t (by omega); omega

/-- Reverse clipping attains every valid window bound, for every finite preview horizon. -/
theorem lookahead_competitive (w : Nat → Nat) (h p q n : Nat)
    (hb : WindowBound w h p q n) : Competitive (lookahead w h n) w p q n := by
  intro req hr x hx
  let y := lookahead w h n req
  obtain ⟨M, hM⟩ := path_bounds x y n
  have hxc := cost_coarea w x M n (fun t ht => by have := (hM t ht).1; omega)
  have hyc := cost_coarea w y M n (fun t ht => by have := (hM t ht).2; omega)
  change q * cost w y n ≤ p * cost w x n
  rw [← hxc, ← hyc, ← sum_mul, ← sum_mul]
  exact sum_mono _ _ _ (fun k _ => bit_bound w h n p q req x _ hb hx hr)

/-- Exact finite-horizon criterion, with integer prices and a proposed factor `p/q`. -/
theorem preview_exact (w : Nat → Nat) (h p q n : Nat)
    (hq : 0 < q) (hw : ∀ t < n, 0 < w t) :
    (∃ A, Valid A n ∧ Preview A h n ∧ Competitive A w p q n) ↔ WindowBound w h p q n := by
  constructor
  · rintro ⟨A, hv, ha, hc⟩
    exact window_bound_necessary A w h p q n hq hw hv ha hc
  · intro hb
    exact ⟨lookahead w h n, lookahead_valid w h n, lookahead_preview w h n, lookahead_competitive w h p q n hb⟩

end LeanProofs.AdjacentTransfer
