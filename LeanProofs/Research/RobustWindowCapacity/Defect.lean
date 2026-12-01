import LeanProofs.Research.RobustWindowCapacity.Cyclic

namespace LeanProofs.Research.RobustWindowCapacity.Cyclic

private theorem sum_unit {α : Type} (xs : List α) (hn : xs.Nodup) (f : α → Nat) :
    (xs.map f).sum = 1 ↔ ∃ j ∈ xs, f j = 1 ∧ ∀ i ∈ xs, i ≠ j → f i = 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, hxs⟩ := List.nodup_cons.mp hn
    have hzero : (xs.map f).sum = 0 ↔ ∀ i ∈ xs, f i = 0 := by
      simp [List.sum_eq_zero_iff_forall_eq_nat]
    simp only [List.map_cons, List.sum_cons]
    constructor
    · intro he
      by_cases hz : f a = 0
      · obtain ⟨j, hj, h1, hrest⟩ := (ih hxs).mp (by omega)
        exact ⟨j, List.mem_cons_of_mem _ hj, h1, fun i hi hne =>
          (List.mem_cons.mp hi).elim (fun h => h ▸ hz) (fun hil => hrest i hil hne)⟩
      · refine ⟨a, by simp, by omega, ?_⟩
        exact fun i hi hne => hzero.mp (by omega) i ((List.mem_cons.mp hi).resolve_left hne)
    · rintro ⟨j, hj, h1, hrest⟩
      rcases List.mem_cons.mp hj with rfl | hmem
      · rw [h1, hzero.mpr (fun i hi => hrest i (List.mem_cons_of_mem _ hi) (fun h => ha (h ▸ hi)))]
      · have hna : a ≠ j := fun h => ha (h.symm ▸ hmem)
        rw [hrest a (by simp) hna, (ih hxs).mpr ⟨j, hmem, h1,
          fun i hi hne => hrest i (List.mem_cons_of_mem _ hi) hne⟩]

theorem cost_one_iff {w r : Nat} {a b : List Bool} (h : allowed w r a b = true) :
    cost w r a b = 1 ↔ ∃ j < w, mixed a b j + 1 = r ∧
      ∀ i < w, i ≠ j → mixed a b i = r := by
  have hm := (allowed_iff.mp h).2.2
  unfold cost
  rw [sum_unit _ List.nodup_range]
  simp only [List.mem_range]
  constructor
  · rintro ⟨j, hj, he, rest⟩
    refine ⟨j, hj, by omega, fun i hi hij => ?_⟩
    have := rest i hi hij
    have := hm i (by omega)
    omega
  · rintro ⟨j, hj, he, rest⟩
    exact ⟨j, hj, by omega, fun i hi hij => by rw [rest i hi hij, Nat.sub_self]⟩

def bit (a : List Bool) (i : Nat) : Nat := flags [a[i]?.getD false]

theorem bit_le_one (a : List Bool) (i : Nat) : bit a i ≤ 1 :=
  flags_le_length _

theorem bit_le_flags {a : List Bool} {i : Nat} (hi : i < a.length) : bit a i ≤ flags a := by
  have hsum := flags_append (a.take (i+1)) (a.drop (i+1))
  rw [List.take_append_drop, List.take_succ_eq_append_getElem hi, flags_append] at hsum
  simp only [bit, List.getElem?_eq_getElem hi, Option.getD_some]
  omega

theorem bit_step {a b : List Bool} {w i : Nat} (ha : a.length = w) (hb : b.length = w)
    (hi : i < w) : mixed a b (i+1) + bit a i = mixed a b i + bit b i := by
  have h1 : i < a.length := by omega
  have h2 : i < b.length := by omega
  simpa only [bit, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.getD_some]
    using mixed_next h1 h2

def HopAt (w : Nat) (a b : List Bool) (p q : Nat) : Prop :=
  bit a p = 1 ∧ bit b p = 0 ∧ bit a q = 0 ∧ bit b q = 1 ∧
    ∀ i < w, i ≠ p → i ≠ q → bit a i = bit b i

private theorem profile {a b : List Bool} {w : Nat} {p : Nat → Nat} (ha : a.length = w)
    (hb : b.length = w) (h0 : mixed a b 0 = p 0)
    (hs : ∀ i < w, p (i+1) + bit a i = p i + bit b i) : ∀ i ≤ w, mixed a b i = p i := by
  intro i
  induction i with
  | zero => exact fun _ => h0
  | succ i ih =>
    intro hi
    have h := bit_step ha hb (by omega : i < w)
    rw [ih (by omega)] at h
    have := hs i (by omega)
    omega

theorem interior_hop_iff {w r : Nat} {a b : List Bool} (ha : a.length = w) (hb : b.length = w)
    (hra : flags a = r) (hrb : flags b = r) :
    (allowed w r a b = true ∧ cost w r a b = 1) ↔ ∃ j, j+1 < w ∧ HopAt w a b j (j+1) := by
  constructor
  · rintro ⟨hv, hc⟩
    obtain ⟨s, hs, he, rest⟩ := (cost_one_iff hv).mp hc
    have hn : s ≠ 0 := by
      intro hz
      subst s
      rw [mixed_start, hra] at he
      omega
    have hprof (i : Nat) (hi : i ≤ w) (hne : i ≠ s) : mixed a b i = r := by
      by_cases h : i < w
      · exact rest i h hne
      · rw [show i = w by omega, mixed_end ha hb, hrb]
    let j := s-1
    have hj : j+1 = s := by dsimp [j]; omega
    have hL := bit_step ha hb (by omega : j < w)
    have hR := bit_step ha hb hs
    rw [hj, hprof j (by omega) (by omega)] at hL
    rw [hprof (s+1) (by omega) (by omega)] at hR
    have b1 := bit_le_one a j
    have b2 := bit_le_one b s
    refine ⟨j, by omega, ?_⟩
    rw [hj]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    intro i hi hp hq
    have hh := bit_step ha hb hi
    rw [hprof i (by omega) hq, hprof (i+1) (by omega) (by omega)] at hh
    omega
  · rintro ⟨j, hj, h1, h2, h3, h4, heq⟩
    have hr : 0 < r := by
      have := bit_le_flags (a := a) (i := j) (by omega)
      omega
    let p := fun i => if i = j+1 then r-1 else r
    have hprof : ∀ i ≤ w, mixed a b i = p i := by
      apply profile ha hb (by simp [mixed_start, hra, p])
      intro i hi
      by_cases h : i = j
      · subst i
        simp [p, h1, h2]
        omega
      by_cases hs : i = j+1
      · subst i
        simp [p, h3, h4]
        omega
      · simp [p, h, hs, heq i hi h hs]
    have hv : allowed w r a b = true := by
      refine allowed_iff.mpr ⟨ha, hb, fun i hi => ?_⟩
      rw [hprof i hi]
      dsimp [p]
      split <;> omega
    refine ⟨hv, (cost_one_iff hv).mpr ⟨j+1, hj, ?_, ?_⟩⟩
    · rw [hprof (j+1) (by omega)]
      simp [p]
      omega
    · intro i hi hne
      rw [hprof i (by omega)]
      simp [p, hne]

def ChangeAt (w : Nat) (a b : List Bool) (j old new : Nat) : Prop :=
  bit a j = old ∧ bit b j = new ∧ ∀ i < w, i ≠ j → bit a i = bit b i

theorem exit_iff {w r : Nat} {a b : List Bool} (hw : 0 < w) (ha : a.length = w) (hb : b.length = w)
    (hr : flags a = r) :
    (allowed w r a b = true ∧ cost w r a b = 0 ∧ flags b ≠ r) ↔
      (ChangeAt w a b (w-1) 1 0 ∧ flags b + 1 = r) := by
  constructor
  · rintro ⟨hv, hc, hbr⟩
    have h := (cost_zero_iff hv).mp hc
    have hlast : w-1 < w := by omega
    have hs := bit_step ha hb hlast
    rw [show w-1+1 = w by omega, mixed_end ha hb, h _ hlast] at hs
    have hcap := (allowed_iff.mp hv).2.2 w (Nat.le_refl _)
    rw [mixed_end ha hb] at hcap
    have h1 := bit_le_one a (w-1)
    have h2 := bit_le_one b (w-1)
    refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
    intro i hi hne
    have hh := bit_step ha hb hi
    rw [h i hi, h (i+1) (by omega)] at hh
    omega
  · rintro ⟨⟨h1, h2, he⟩, hrb⟩
    let p := fun i => if i < w then r else r-1
    have hp : ∀ i ≤ w, mixed a b i = p i := by
      apply profile ha hb (by simp [mixed_start, hr, p, hw])
      intro i hi
      by_cases heq : i = w-1
      · subst i
        simp [p, h1, h2, show w-1 < w by omega, show ¬w-1+1 < w by omega]
        omega
      · simp [p, hi, show i+1 < w by omega, he i hi heq]
    have hv : allowed w r a b = true := by
      refine allowed_iff.mpr ⟨ha, hb, fun i hi => ?_⟩
      rw [hp i hi]
      dsimp [p]
      split <;> omega
    exact ⟨hv, (cost_zero_iff hv).mpr (fun i hi => by rw [hp i (by omega)]; simp [p, hi]), by omega⟩

theorem entry_iff {w r : Nat} {a b : List Bool} (hw : 0 < w) (ha : a.length = w) (hb : b.length = w)
    (hr : flags a + 1 = r) :
    (allowed w r a b = true ∧ cost w r a b = 1 ∧ flags b = r) ↔ ChangeAt w a b 0 0 1 := by
  constructor
  · rintro ⟨hv, hc, hrb⟩
    obtain ⟨j, _, _, hrest⟩ := (cost_one_iff hv).mp hc
    have h0 : j = 0 := by
      by_cases hn : j = 0
      · exact hn
      · have hh := hrest 0 hw (Ne.symm hn)
        rw [mixed_start] at hh
        omega
    subst j
    have hrest' (i : Nat) (hi : 0 < i) (hw' : i ≤ w) : mixed a b i = r := by
      by_cases hl : i < w
      · exact hrest i hl (by omega)
      · rw [show i = w by omega, mixed_end ha hb, hrb]
    have hh := bit_step ha hb hw
    rw [mixed_start, hrest' 1 (by omega) (by omega)] at hh
    have h1 := bit_le_one a 0
    have h2 := bit_le_one b 0
    refine ⟨by omega, by omega, ?_⟩
    intro i hi hne
    have hs := bit_step ha hb hi
    rw [hrest' i (by omega) (by omega), hrest' (i+1) (by omega) (by omega)] at hs
    omega
  · rintro ⟨h1, h2, he⟩
    let p := fun i => if i = 0 then flags a else r
    have hp : ∀ i ≤ w, mixed a b i = p i := by
      apply profile ha hb (by simp [mixed_start, p])
      intro i hi
      by_cases h : i = 0
      · subst i
        simp [p, h1, h2, hr]
      · simp [p, h, he i hi h]
    have hv : allowed w r a b = true := by
      refine allowed_iff.mpr ⟨ha, hb, fun i hi => ?_⟩
      rw [hp i hi]
      dsimp [p]
      split <;> omega
    refine ⟨hv, (cost_one_iff hv).mpr ⟨0, hw, ?_, ?_⟩, ?_⟩
    · simpa [mixed_start] using hr
    · intro i hi hne
      rw [hp i (by omega)]
      simp [p, hne]
    · simpa [mixed_end ha hb, p, show w ≠ 0 by omega] using hp w (Nat.le_refl _)

private theorem eq_of_bits {a b : List Bool} {w : Nat} (ha : a.length = w) (hb : b.length = w)
    (h : ∀ i < w, bit a i = bit b i) : a = b := by
  apply List.ext_getElem (ha.trans hb.symm)
  intro i hi hj
  have he := h i (by omega)
  simp only [bit, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some] at he
  cases hua : a[i] <;> cases hub : b[i] <;> simp [flags, hua, hub] at he ⊢

def Seam (w r : Nat) (a b c : List Bool) : Prop :=
  allowed w r a b = true ∧ cost w r a b = 0 ∧ flags b ≠ r ∧
    allowed w r b c = true ∧ cost w r b c = 1

theorem seam_hop_iff {w r : Nat} {a c : List Bool} (hw : 1 < w) (ha : a.length = w)
    (hc : c.length = w) (hra : flags a = r) (hrc : flags c = r) :
    (∃ b, Seam w r a b c) ↔ HopAt w a c (w-1) 0 := by
  have hw' : 0 < w := by omega
  have hw'' : w-1 ≠ 0 := by omega
  constructor
  · rintro ⟨b, hv, hzb, hu, hvc, huc⟩
    have hb := (allowed_iff.mp hv).2.1
    obtain ⟨⟨h1, h2, he⟩, hrb⟩ := (exit_iff hw' ha hb hra).mp ⟨hv, hzb, hu⟩
    obtain ⟨h3, h4, hf⟩ := (entry_iff hw' hb hc hrb).mp ⟨hvc, huc, hrc⟩
    exact ⟨h1, (hf _ (by omega) hw'').symm.trans h2, (he 0 hw' (Ne.symm hw'')).trans h3, h4,
      fun i hi hn hn' => (he i hi hn).trans (hf i hi hn')⟩
  · rintro ⟨h1, h2, h3, h4, he⟩
    let b := a.set (w-1) false
    have hb : b.length = w := by simp [b, ha]
    have hzero : bit b (w-1) = 0 := by
      simp [bit, b, List.getElem?_set_self (show w-1 < a.length by omega), flags]
    have hkeep (i : Nat) (hi : i ≠ w-1) : bit b i = bit a i := by
      simp [bit, b, List.getElem?_set_ne (Ne.symm hi)]
    have hr0 := bit_le_flags (a := a) (i := w-1) (by omega)
    have hrb : flags b + 1 = r := by
      let p := fun i => if i < w then r else r-1
      have hp : ∀ i ≤ w, mixed a b i = p i := by
        apply profile ha hb (by simp [mixed_start, hra, p, hw'])
        intro i hi
        by_cases heq : i = w-1
        · subst i
          simp [p, h1, hzero, show w-1 < w by omega, show ¬w-1+1 < w by omega]
          omega
        · simp [p, hi, show i+1 < w by omega, hkeep i heq]
      have hh := hp w (Nat.le_refl _)
      rw [mixed_end ha hb] at hh
      simp [p] at hh
      omega
    obtain ⟨hv, hcost, hunsat⟩ := (exit_iff hw' ha hb hra).mpr
      ⟨⟨h1, hzero, fun i _ hi => (hkeep i hi).symm⟩, hrb⟩
    have hentry : ChangeAt w b c 0 0 1 := by
      refine ⟨(hkeep 0 (Ne.symm hw'')).trans h3, h4, fun i hi hne => ?_⟩
      by_cases h : i = w-1
      · subst i
        exact hzero.trans h2.symm
      · exact (hkeep i h).trans (he i hi h hne)
    obtain ⟨hvb, hcb, _⟩ := (entry_iff hw' hb hc hrb).mpr hentry
    exact ⟨b, hv, hcost, hunsat, hvb, hcb⟩

theorem seam_unique {w r : Nat} {a b b' c : List Bool} (hw : 0 < w) (hra : flags a = r)
    (h : Seam w r a b c) (h' : Seam w r a b' c) : b = b' := by
  have ⟨ha, hb, _⟩ := allowed_iff.mp h.1
  have hb' := (allowed_iff.mp h'.1).2.1
  have h1 := ((exit_iff hw ha hb hra).mp ⟨h.1, h.2.1, h.2.2.1⟩).1
  have h2 := ((exit_iff hw ha hb' hra).mp ⟨h'.1, h'.2.1, h'.2.2.1⟩).1
  apply eq_of_bits hb hb'
  intro i hi
  by_cases hj : i = w-1
  · subst i
    exact h1.2.1.trans h2.2.1.symm
  · exact (h1.2.2 i hi hj).symm.trans (h2.2.2 i hi hj)

end LeanProofs.Research.RobustWindowCapacity.Cyclic
