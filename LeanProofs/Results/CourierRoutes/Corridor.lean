import Lean

namespace LeanProofs.Results.CourierRoutes

abbrev Height := Nat → Int

def Step (a b : Int) : Prop := a - 1 ≤ b ∧ b ≤ a + 1

structure Fits (l u h : Height) (n : Nat) : Prop where
  within : ∀ i, i ≤ n → l i ≤ h i ∧ h i ≤ u i
  step : ∀ i, i < n → Step (h i) (h (i + 1))

structure Envelope (l u : Height) (n : Nat) : Prop where
  lower : Fits l u l n
  upper : Fits l u u n

private theorem Fits.prefix (h : Fits l u w n) (hm : m ≤ n) : Fits l u w m :=
  ⟨fun i hi => h.within i (by omega), fun i hi => h.step i (by omega)⟩

private theorem Envelope.prefix (h : Envelope l u n) (hm : m ≤ n) : Envelope l u m :=
  ⟨h.lower.prefix hm, h.upper.prefix hm⟩

def flat (a b : Int) : Nat := if a = b then 1 else 0

def flats (w : Height) : Nat → Nat
  | 0 => 0
  | n + 1 => flats w n + flat (w n) (w (n + 1))

def phase (w : Height) (i : Nat) : Int := (w i + (i : Int)) % 2

def switch (p q : Int) : Nat := if p = q then 0 else 1

private theorem switch_triangle (a b c : Int) : switch a c ≤ switch a b + switch b c := by
  unfold switch
  split <;> split <;> split <;> omega

private theorem phase_step (hs : Step (w i) (w (i+1))) :
    flat (w i) (w (i+1)) = switch (phase w i) (phase w (i+1)) := by
  unfold Step at hs
  unfold flat switch phase
  split <;> split <;> omega

private theorem flats_parity (h : Fits l u w n) :
    ((flats w n : Int) + phase w 0) % 2 = phase w n := by
  induction n with
  | zero => simp [flats, phase]
  | succ n ih =>
    have hp := ih (h.prefix (by omega))
    have hs := h.step n (by omega)
    simp only [flats, Int.natCast_add]
    rw [phase_step hs]
    unfold switch phase at *
    split <;> omega

theorem flats_endpoint_parity (h : Fits l u w n) :
    (flats w n : Int) % 2 = (w n + (n : Int) - w 0) % 2 := by
  have hp := flats_parity h
  unfold phase at hp
  omega

def clip (lo hi a : Int) : Int := max lo (min hi a)

def greedy (l u : Height) : Height
  | 0 => l 0
  | n+1 => clip (l (n+1)) (u (n+1)) (greedy l u n)

private theorem clip_spec (hle : a ≤ b) :
    a ≤ clip a b t ∧ clip a b t ≤ b := by
  simp only [clip, Int.max_def, Int.min_def]
  split <;> (try split) <;> omega

private theorem greedy_fits (e : Envelope l u n) : Fits l u (greedy l u) n := by
  have hw : ∀ i, i ≤ n → l i ≤ greedy l u i ∧ greedy l u i ≤ u i := by
    intro i hi
    cases i with
    | zero => exact e.lower.within 0 hi
    | succ i => exact clip_spec (e.lower.within (i+1) hi).2
  refine ⟨hw, ?_⟩
  intro i hi
  have hlo := e.lower.step i hi
  have hup := e.upper.step i hi
  have hap := hw i (by omega)
  simp only [Step, greedy, clip, Int.max_def, Int.min_def] at *
  split <;> split <;> omega

private def dist (a b : Int) : Int := if a ≤ b then b-a else a-b

private theorem dist_triangle (a b c : Int) : dist a c ≤ dist a b + dist b c := by
  unfold dist
  split <;> split <;> split <;> omega

private theorem dist_clip (h : lo ≤ b ∧ b ≤ hi) :
    dist a (clip lo hi a) + dist (clip lo hi a) b = dist a b := by
  simp only [clip, Int.max_def, Int.min_def, dist]
  repeat' split <;> omega

private theorem dist_step (s : Step a b) : dist a b = 1 - (flat a b : Int) := by
  unfold Step at s
  unfold dist flat
  split <;> split <;> omega

private theorem greedy_optimal (e : Envelope l u n) (h0 : l 0 = u 0)
    (h : Fits l u w n) :
    (flats w n : Int) + dist (greedy l u n) (w n) ≤ (flats (greedy l u) n : Int) := by
  induction n with
  | zero =>
    have h0' := h.within 0 (by omega)
    have he : w 0 = l 0 := by omega
    simp [flats, greedy, he, dist]
  | succ n ih =>
    have hprev := ih (e.prefix (by omega)) (h.prefix (by omega))
    have hs := dist_step (h.step n (by omega))
    have hg := dist_step ((greedy_fits e).step n (by omega))
    have hc := dist_clip (a := greedy l u n) (h.within (n+1) (by omega))
    have ht := dist_triangle (greedy l u n) (w n) (w (n+1))
    change dist (greedy l u n) (greedy l u (n+1)) +
      dist (greedy l u (n+1)) (w (n+1)) = dist (greedy l u n) (w (n+1)) at hc
    simp only [flats, Int.natCast_add]
    omega

theorem flats_le_greedy (e : Envelope l u n) (h0 : l 0 = u 0) (h : Fits l u w n) :
    flats w n ≤ flats (greedy l u) n := by
  have hh := greedy_optimal e h0 h
  unfold dist at hh
  split at hh <;> omega

def anchor (l u : Height) : Nat → Nat
  | 0 => 0
  | n+1 => if l (n+1) = u (n+1) then n+1 else anchor l u n

def forced (l u : Height) : Nat → Nat
  | 0 => 0
  | n+1 => forced l u n +
      (if l (n+1) = u (n+1) then switch (phase l (anchor l u n)) (phase l (n+1)) else 0)

private theorem anchor_spec (h0 : l 0 = u 0) : ∀ n,
    anchor l u n ≤ n ∧ l (anchor l u n) = u (anchor l u n) ∧
    ∀ i, anchor l u n < i → i ≤ n → l i ≠ u i := by
  intro n
  induction n with
  | zero => exact ⟨by simp [anchor], h0, fun i ha hi => by simp [anchor] at ha; omega⟩
  | succ n ih =>
    by_cases hc : l (n+1) = u (n+1)
    · simp only [anchor, hc, ite_true]
      exact ⟨by omega, trivial, fun i ha hi => by omega⟩
    · simp only [anchor, hc, ite_false]
      refine ⟨by omega, ih.2.1, ?_⟩
      intro i ha hi
      by_cases he : i = n+1
      · simpa [he] using hc
      · exact ih.2.2 i ha (by omega)

private theorem forced_aux (h : Fits l u w n) (h0 : l 0 = u 0) :
    forced l u n + switch (phase l (anchor l u n)) (phase w n) ≤ flats w n := by
  induction n with
  | zero =>
    have hh := h.within 0 (by omega)
    have hw : w 0 = l 0 := by omega
    simp [anchor, forced, flats, phase, switch, hw]
  | succ n ih =>
    have ht := ih (h.prefix (by omega))
    have hs := phase_step (h.step n (by omega))
    have tri := switch_triangle (phase l (anchor l u n)) (phase w n) (phase w (n+1))
    by_cases hc : l (n+1) = u (n+1)
    · have hw := h.within (n+1) (by omega)
      have he : phase w (n+1) = phase l (n+1) := by unfold phase; congr 2 <;> omega
      have hz : switch (phase l (n+1)) (phase l (n+1)) = 0 := by simp [switch]
      simp only [forced, anchor, hc, ite_true, flats, he, hz, Nat.add_zero]
      rw [he] at tri hs
      omega
    · simp only [forced, anchor, hc, ite_false, flats, Nat.add_zero]
      omega

theorem forced_le_flats (h : Fits l u w n) (h0 : l 0 = u 0) : forced l u n ≤ flats w n := by
  have := forced_aux h h0
  omega

private def rounded (l : Height) (p : Int) : Height :=
  fun i => l i + if phase l i = p then 0 else 1

private theorem rounded_within {l u : Height} (hl : l i ≤ u i) (hp : l i = u i → phase l i = p) :
    l i ≤ rounded l p i ∧ rounded l p i ≤ u i := by
  unfold rounded
  split <;> omega

private theorem rounded_phase (hp : 0 ≤ p ∧ p < 2) : phase (rounded l p) i = p := by
  change ((l i + (if (l i + (i : Int)) % 2 = p then 0 else 1) + (i : Int)) % 2 = p)
  by_cases he : (l i + (i : Int)) % 2 = p <;> simp only [he, ite_true, ite_false] <;> omega

private theorem rounded_step (hp : 0 ≤ p ∧ p < 2) (hs : Step (l i) (l (i+1))) :
    Step (rounded l p i) (rounded l p (i+1)) := by
  unfold rounded phase Step at *
  split <;> split <;> omega

private theorem rounded_plateau (hp : 0 ≤ p ∧ p < 2) (hq : 0 ≤ q ∧ q < 2)
    (hne : p ≠ q) (he : l i = l (i+1)) : rounded l p i = rounded l q (i+1) := by
  unfold rounded phase
  split <;> split <;> omega

private theorem phase_range (l : Height) (i : Nat) : 0 ≤ phase l i ∧ phase l i < 2 := by
  unfold phase
  omega

private theorem plateau (h : Fits l u l n) (hk : k ≤ n) (hne : phase l k ≠ phase l n) :
    ∃ i, k ≤ i ∧ i < n ∧ l i = l (i+1) := by
  induction n with
  | zero =>
    have he : k = 0 := by omega
    exact False.elim (hne (congrArg (phase l) he))
  | succ n ih =>
    have hkn : k ≤ n := by
      apply Classical.byContradiction
      intro hn
      exact hne (congrArg (phase l) (show k = n+1 by omega))
    by_cases he : phase l k = phase l n
    · refine ⟨n, hkn, by omega, ?_⟩
      have hs := phase_step (h.step n (by omega))
      apply Classical.byContradiction
      intro hd
      simp [flat, switch, hd, ← he, hne] at hs
    · obtain ⟨i, hki, hin, hp⟩ := ih (h.prefix (by omega)) hkn he
      exact ⟨i, hki, by omega, hp⟩

private theorem extend_segment (e : Envelope l u n) (hk : k < n)
    (h : Fits l u w k) (ha : l k = u k)
    (openSegment : ∀ i, k < i → i < n → l i ≠ u i) :
    ∃ v, Fits l u v n ∧ flats v n = flats w k + switch (phase l k) (phase l n) := by
  let p := phase l k
  let q := phase l n
  have hcut : ∃ s, k ≤ s ∧ s ≤ n ∧ (s < n ↔ p ≠ q) ∧ (s < n → l s = l (s+1)) := by
    by_cases he : p = q
    · exact ⟨n, by omega, by omega, by simp [he], fun h => by omega⟩
    · obtain ⟨s, hks, hsn, hs⟩ := plateau e.lower (by omega) he
      exact ⟨s, hks, by omega, by simp [hsn, he], fun _ => hs⟩
  obtain ⟨s, hks, hsn, hswitch, hplateau⟩ := hcut
  let r : Height := fun i => if s < i then rounded l q i else rounded l p i
  let v : Height := fun i => if i ≤ k then w i else r i
  have hwk := h.within k (by omega)
  have hrk : r k = w k := by
    have hsk : ¬ s < k := by omega
    have he : w k = l k := by omega
    simp [r, hsk, rounded, p, he]
  have hvr : ∀ i, k ≤ i → v i = r i := by
    intro i hi
    by_cases hik : i = k
    · subst i; simp [v, hrk]
    · have hn : ¬ i ≤ k := by omega
      simp [v, hn]
  have hse : ∀ i, k ≤ i → i < n → Step (v i) (v (i+1)) ∧
      flat (v i) (v (i+1)) = (if i = s then 1 else 0) := by
    intro i hi hin
    rw [hvr i hi, hvr (i+1) (by omega)]
    by_cases hes : i = s
    · subst i
      have hh := hplateau hin
      have hh' := rounded_plateau (phase_range l k) (phase_range l n) (hswitch.mp hin) hh
      simp [r, p, q, hh', flat, Step] <;> omega
    · have hh := e.lower.step i hin
      have stay (t : Int) (ht : 0 ≤ t ∧ t < 2) :
          Step (rounded l t i) (rounded l t (i+1)) ∧
            flat (rounded l t i) (rounded l t (i+1)) = 0 := by
        have hs := rounded_step ht hh
        exact ⟨hs, by rw [phase_step hs, rounded_phase ht, rounded_phase ht]; simp [switch]⟩
      by_cases hsi : s < i
      · have hsi' : s < i+1 := by omega
        simpa [r, hsi, hsi', hes] using stay q (phase_range l n)
      · have hsi' : ¬ s < i+1 := by omega
        simpa [r, hsi, hsi', hes] using stay p (phase_range l k)
  refine ⟨v, ⟨?_, ?_⟩, ?_⟩
  · intro i hin
    by_cases hik : i ≤ k
    · simpa [v, hik] using h.within i hik
    · rw [hvr i (by omega)]
      have hlu := (e.lower.within i hin).2
      have hpins : l i = u i → i = n := by
        intro he
        apply Classical.byContradiction
        intro hne
        exact openSegment i (by omega) (by omega) he
      unfold r
      split
      · apply rounded_within hlu
        intro he
        have hh := hpins he
        simp [q, hh]
      · rename_i hs
        apply rounded_within hlu
        intro he
        have hh := hpins he
        subst i
        have hpq : p = q := Classical.byContradiction (fun hne => hs (hswitch.mpr hne))
        exact hpq.symm
  · intro i hi
    by_cases hik : i < k
    · simpa [v, show i ≤ k by omega, show i+1 ≤ k by omega] using h.step i hik
    · exact (hse i (by omega) hi).1
  · have hc : ∀ i, i ≤ k → flats v i = flats w i := by
      intro i
      induction i with
      | zero => simp [flats]
      | succ i ih =>
        intro hi
        simp [flats, ih (by omega), v, show i ≤ k by omega, hi]
    have hf : ∀ i, k ≤ i → i ≤ n → flats v i = flats w k + (if s < i then 1 else 0) := by
      intro i
      induction i with
      | zero =>
        intro hi _
        have he : k = 0 := by omega
        simp [he, flats]
      | succ i ih =>
        intro hi hin
        by_cases he : i+1 = k
        · rw [he, hc k (by omega), ite_eq_right (by omega), Nat.add_zero]
        · rw [flats, ih (by omega) (by omega), (hse i (by omega) (by omega)).2]
          split <;> split <;> split <;> omega
    rw [hf n (by omega) (by omega)]
    by_cases hsn' : s < n
    · simp [hsn', switch, show phase l k ≠ phase l n from hswitch.mp hsn']
    · have he : phase l k = phase l n := Classical.byContradiction (fun hne => hsn' (hswitch.mpr hne))
      simp [hsn', switch, he]

private theorem forced_constant {l u : Height} (openSegment : ∀ i, k < i → i ≤ n → l i ≠ u i)
    (hkn : k ≤ n) : forced l u n = forced l u k := by
  induction n with
  | zero =>
    have he : k = 0 := by omega
    rw [he]
  | succ n ih =>
    by_cases he : k = n+1
    · subst k; rfl
    · simp [forced, openSegment (n+1) (by omega) (by omega)]
      exact ih (fun i hi hin => openSegment i hi (by omega)) (by omega)

theorem forced_attained (e : Envelope l u n) (h0 : l 0 = u 0) (hn : l n = u n) :
    ∃ w, Fits l u w n ∧ flats w n = forced l u n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact ⟨l, e.lower, rfl⟩
    | succ n =>
      obtain ⟨hk, ha, hop⟩ := anchor_spec h0 n
      obtain ⟨w, hw, hf⟩ := ih (anchor l u n) (by omega) (e.prefix (by omega)) ha
      obtain ⟨v, hv, hfv⟩ := extend_segment e (by omega) hw ha
        (fun i hi hin => hop i hi (by omega))
      refine ⟨v, hv, ?_⟩
      simp [hfv, hf, forced, hn, forced_constant hop hk]

private def raised (w : Height) (i : Nat) : Height := fun j => w j + if i = j then 1 else 0

private theorem lowest_deficit (w v : Height) (n : Nat)
    (he : ∃ j, j ≤ n ∧ w j < v j) :
    ∃ i, i ≤ n ∧ w i < v i ∧ ∀ j, j ≤ n → w j < v j → w i ≤ w j := by
  induction n with
  | zero =>
    obtain ⟨j, hj, hw⟩ := he
    have : j = 0 := by omega
    subst j
    refine ⟨0, by omega, hw, ?_⟩
    intro j hj _
    rw [show j = 0 by omega]
    exact Int.le_refl _
  | succ n ih =>
    by_cases hp : ∃ j, j ≤ n ∧ w j < v j
    · obtain ⟨i, hi, hd, hm⟩ := ih hp
      by_cases hh : w (n+1) < v (n+1) ∧ w (n+1) < w i
      · refine ⟨n+1, by omega, hh.1, ?_⟩
        intro j hj hjd
        by_cases he : j = n+1
        · simp [he]
        · have := hm j (by omega) hjd
          omega
      · refine ⟨i, by omega, hd, ?_⟩
        intro j hj hjd
        by_cases he : j = n+1
        · subst j; omega
        · exact hm j (by omega) hjd
    · obtain ⟨j, hj, hd⟩ := he
      have hj' : j = n+1 := by
        by_cases hk : j ≤ n
        · exact False.elim (hp ⟨j, hk, hd⟩)
        · omega
      subst j
      refine ⟨n+1, by omega, hd, ?_⟩
      intro j hj hd'
      by_cases hk : j ≤ n
      · exact False.elim (hp ⟨j, hk, hd'⟩)
      · have : j = n+1 := by omega
        simp [this]

private theorem raise_fits (hw : Fits l u w n) (hv : Fits l u v n)
    (hle : ∀ j, j ≤ n → w j ≤ v j) (hi : i ≤ n) (hd : w i < v i)
    (hm : ∀ j, j ≤ n → w j < v j → w i ≤ w j) :
    Fits l u (raised w i) n ∧ ∀ j, j ≤ n → raised w i j ≤ v j := by
  have hb : ∀ j, j ≤ n → w j ≤ raised w i j ∧ raised w i j ≤ v j := by
    intro j hj
    have := hle j hj
    by_cases he : i = j
    · subst j; simp only [raised, ite_true]; omega
    · simp [raised, he, this]
  refine ⟨⟨?_, ?_⟩, fun j hj => (hb j hj).2⟩
  · intro j hj
    have h0 := (hw.within j hj).1
    have h1 := (hv.within j hj).2
    have := hb j hj
    omega
  · intro j hj
    have hs := hw.step j hj
    have ht := hv.step j hj
    unfold Step at *
    by_cases he : i = j
    · subst i
      have hmin : w j ≤ w (j+1) := by
        by_cases he' : w (j+1) < w j
        · exact hm (j+1) (by omega) (by omega)
        · omega
      simp only [raised, ite_true, show j ≠ j+1 by omega, ite_false]
      omega
    · by_cases he' : i = j+1
      · subst i
        have hmin : w (j+1) ≤ w j := by
          by_cases hh : w j < w (j+1)
          · exact hm j (by omega) (by omega)
          · omega
        simp only [raised, he, ite_true, ite_false]
        omega
      · simpa [raised, he, he'] using hs

private def total (w : Height) : Nat → Int
  | 0 => w 0
  | n+1 => total w n + w (n+1)

private theorem total_mono (h : ∀ i, i ≤ n → w i ≤ v i) : total w n ≤ total v n := by
  induction n with
  | zero => exact h 0 (by omega)
  | succ n ih =>
    have hp := ih (fun i hi => h i (by omega))
    have ht := h (n+1) (by omega)
    simp only [total]
    omega

private theorem total_raise (w : Height) (i n : Nat) :
    total (raised w i) n = total w n + if i ≤ n then 1 else 0 := by
  induction n with
  | zero => simp [total, raised]
  | succ n ih =>
    simp only [total, ih, raised]
    split <;> split <;> split <;> omega

private theorem same_flats (h : ∀ i, i ≤ n → w i = v i) : flats w n = flats v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [flats, ih (fun i hi => h i (by omega)), h n (by omega), h (n+1) (by omega)]

private theorem flats_change (i : Nat) (he : ∀ j, j ≠ i → w j = v j) :
    flats w n ≤ flats v n + (if i < n then 1 else 0) + (if 0 < i ∧ i ≤ n then 1 else 0) := by
  induction n with
  | zero => simp [flats]
  | succ n ih =>
    have hb (a b : Int) : flat a b ≤ 1 := by unfold flat; split <;> omega
    have hbw := hb (w n) (w (n+1))
    simp only [flats]
    by_cases h1 : n = i
    · subst i
      simp only [Nat.lt_succ_self, ite_true, Nat.lt_irrefl, ite_false, Nat.add_zero] at *
      by_cases hn : 0 < n
      · simp [hn] at *; omega
      · simp [show n = 0 by omega] at *; omega
    · by_cases h2 : n+1 = i
      · subst i
        simp [show ¬n+1 < n by omega, show ¬n+1 ≤ n by omega] at ih
        simp only [Nat.lt_irrefl, ite_false, Nat.zero_lt_succ, Nat.le_refl, and_self, ite_true, Nat.add_zero]
        omega
      · rw [he n h1, he (n+1) h2]
        split <;> split <;> split at ih <;> (try split at ih) <;> omega

private def Between (a b f : Nat) : Prop := (a ≤ f ∧ f ≤ b) ∨ (b ≤ f ∧ f ≤ a)

private theorem flats_sameParity (h0 : l 0 = u 0) (hn : l n = u n)
    (hw : Fits l u w n) (hv : Fits l u v n) : flats w n % 2 = flats v n % 2 := by
  have hw0 := hw.within 0 (by omega)
  have hv0 := hv.within 0 (by omega)
  have hwn := hw.within n (by omega)
  have hvn := hv.within n (by omega)
  have hstart : phase w 0 = phase v 0 := by unfold phase; congr 2 <;> omega
  have hend : phase w n = phase v n := by unfold phase; congr 2 <;> omega
  have pw := flats_parity hw
  have pv := flats_parity hv
  omega

private theorem between_ordered (h0 : l 0 = u 0) (hn : l n = u n)
    (hv : Fits l u v n) (hw : Fits l u w n) (hle : ∀ i, i ≤ n → w i ≤ v i)
    (hf : Between (flats w n) (flats v n) f) (hp : f % 2 = flats v n % 2) :
    ∃ r, Fits l u r n ∧ flats r n = f := by
  let measure (r : Height) := (total v n - total r n).toNat
  suffices ∀ m, ∀ r, measure r = m → Fits l u r n → (∀ i, i ≤ n → r i ≤ v i) →
      Between (flats r n) (flats v n) f → ∃ s, Fits l u s n ∧ flats s n = f by
    exact this (measure w) w rfl hw hle hf
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro r hm hr hrel hbetween
    by_cases heq : flats r n = f
    · exact ⟨r, hr, heq⟩
    have hex : ∃ j, j ≤ n ∧ r j < v j := by
      apply Classical.byContradiction
      intro hh
      have hs : ∀ j, j ≤ n → r j = v j := by
        intro j hj
        have := hrel j hj
        by_cases hlt : r j < v j
        · exact False.elim (hh ⟨j, hj, hlt⟩)
        · omega
      have hsame := same_flats hs
      unfold Between at hbetween
      omega
    obtain ⟨i, hi, hd, hlo⟩ := lowest_deficit r v n hex
    obtain ⟨hr', hle'⟩ := raise_fits hr hv hrel hi hd hlo
    have hmeasure : measure (raised r i) < m := by
      have hh := total_mono hle'
      have hz := total_raise r i n
      rw [ite_eq_left hi] at hz
      unfold measure at *
      omega
    apply ih (measure (raised r i)) hmeasure (raised r i) rfl hr' hle'
    have hchange : ∀ j, j ≠ i → raised r i j = r j := by
      intro j hj
      simp [raised, Ne.symm hj]
    have hab := flats_change (n := n) i hchange
    have hba := flats_change (n := n) i (fun j hj => (hchange j hj).symm)
    have hparity := flats_sameParity h0 hn hr hv
    have hcap (p : Prop) [Decidable p] : (if p then 1 else 0 : Nat) ≤ 1 := by
      split <;> omega
    have hfirst := hcap (i < n)
    have hsecond := hcap (0 < i ∧ i ≤ n)
    unfold Between at hbetween ⊢
    omega

theorem flat_spectrum (e : Envelope l u n) (h0 : l 0 = u 0) (hn : l n = u n) (f : Nat) :
    (∃ w, Fits l u w n ∧ flats w n = f) ↔
      forced l u n ≤ f ∧ f ≤ flats (greedy l u) n ∧ f % 2 = flats l n % 2 := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨forced_le_flats hw h0, flats_le_greedy e h0 hw, flats_sameParity h0 hn hw e.lower⟩
  · rintro ⟨hlo, hhi, hp⟩
    by_cases hh : f ≤ flats l n
    · obtain ⟨w, hw, he⟩ := forced_attained e h0 hn
      have hb : Between (flats l n) (flats w n) f := Or.inr ⟨by omega, hh⟩
      exact between_ordered h0 hn hw e.lower (fun i hi => (hw.within i hi).1) hb
        (hp.trans (flats_sameParity h0 hn e.lower hw))
    · have hg := greedy_fits e
      have hb : Between (flats l n) (flats (greedy l u) n) f := Or.inl ⟨by omega, hhi⟩
      exact between_ordered h0 hn hg e.lower (fun i hi => (hg.within i hi).1) hb
        (hp.trans (flats_sameParity h0 hn e.lower hg))

end LeanProofs.Results.CourierRoutes
