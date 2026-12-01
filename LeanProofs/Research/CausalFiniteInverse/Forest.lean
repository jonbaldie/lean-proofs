import LeanProofs.Research.CausalFiniteInverse.Transfers

namespace LeanProofs.Research.CausalFiniteInverse

open BoundedRunCompression

/-- No nonzero signed unit circulation is supported on the selected edges. -/
def TransferGraph.IsForest (G : TransferGraph n m) (selected : Nat → Prop) : Prop :=
  ∀ d : Nat → Int,
    (∀ e, d e ≠ 0 → e < m ∧ selected e) →
    (∀ e, d e = -1 ∨ d e = 0 ∨ d e = 1) →
    G.balance d = (fun _ => 0) → ∀ e, d e = 0

private def loose (caps : Nat → Nat) (f : Nat → Int) (e : Nat) : Bool :=
  decide (f e % (caps e : Int) ≠ 0)

private theorem count_strict {a b : Nat → Bool} {es : List Nat}
    (h : ∀ e ∈ es, a e = true → b e = true)
    (hit : ∃ e ∈ es, a e = false ∧ b e = true) : es.countP a < es.countP b := by
  have weak {es : List Nat} (h : ∀ e ∈ es, a e = true → b e = true) :
      es.countP a ≤ es.countP b := by
    induction es with
    | nil => simp
    | cons e es ih =>
      have ih := ih (fun i hi => h i (by simp [hi]))
      have he := h e (by simp)
      cases ha : a e <;> cases hb : b e <;> simp_all <;> omega
  induction es with
  | nil => simp at hit
  | cons e es ih =>
    have h' i (hi : i ∈ es) := h i (by simp [hi])
    have he := h e (by simp)
    obtain ⟨i, hi, ha, hb⟩ := hit
    rcases List.mem_cons.mp hi with rfl | hi
    · have hw := weak h'
      simp [ha, hb]
      omega
    · have hi := ih h' ⟨i, hi, ha, hb⟩
      cases ha' : a e <;> cases hb' : b e <;> simp_all <;> omega

private def InBox (m : Nat) (lim f : Nat → Int) : Prop :=
  ∀ e < m, -lim e ≤ f e ∧ f e ≤ lim e

private theorem push_cycle (G : TransferGraph n m) (caps : Nat → Nat) (lim f d : Nat → Int)
    (hl : ∀ e < m, (caps e : Int) ∣ lim e) (hf : InBox m lim f)
    (hd : ∀ e, d e ≠ 0 → e < m ∧ f e % (caps e : Int) ≠ 0)
    (hs : ∀ e, d e = -1 ∨ d e = 0 ∨ d e = 1)
    (hb : G.balance d = (fun _ => 0)) (h : ∃ e, d e ≠ 0) :
    ∃ g, InBox m lim g ∧ G.balance g = G.balance f ∧
      (List.range m).countP (loose caps g) < (List.range m).countP (loose caps f) := by
  let active := (List.range m).filter (fun e => decide (d e ≠ 0))
  have mem_active (e : Nat) : e ∈ active ↔ e < m ∧ d e ≠ 0 := by simp [active]
  let room (e : Nat) := if d e = 1 then lim e - f e else lim e + f e
  have pos (e : Nat) (he : e ∈ active) : 0 < room e := by
    obtain ⟨hem, hed⟩ := (mem_active e).mp he
    obtain ⟨hlo, hhi⟩ := hf e hem
    have hn := (hd e hed).2
    have hu : f e ≠ lim e := by
      intro eq
      exact hn (eq ▸ Int.emod_eq_zero_of_dvd (hl e hem))
    have hw : f e ≠ -lim e := by
      intro eq
      exact hn (eq ▸ Int.emod_eq_zero_of_dvd (Int.dvd_neg.mpr (hl e hem)))
    simp only [room]
    split <;> omega
  let rooms := active.map room
  have ne : rooms ≠ [] := by
    obtain ⟨e, he⟩ := h
    have hm : room e ∈ rooms := List.mem_map.mpr ⟨e, (mem_active e).mpr ⟨(hd e he).1, he⟩, rfl⟩
    intro eq
    simp [eq] at hm
  obtain ⟨t, ht⟩ : ∃ t, rooms.min? = some t := by
    cases he : rooms.min? with
    | none => exact False.elim (ne (List.min?_eq_none_iff.mp he))
    | some t => exact ⟨t, rfl⟩
  obtain ⟨htmem, htmin⟩ := List.min?_eq_some_iff.mp ht
  obtain ⟨j, hj, hjt⟩ := List.mem_map.mp htmem
  have htpos : 0 < t := hjt ▸ pos j hj
  let g : Nat → Int := fun e => f e + t * d e
  have g_fixed (e : Nat) (he : d e = 0) : g e = f e := by simp [g, he]
  refine ⟨g, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨hlow, hhigh⟩ := hf e he
    by_cases hz : d e = 0
    · simpa [g_fixed e hz] using hf e he
    · have hroom := htmin (room e) (List.mem_map.mpr ⟨e, (mem_active e).mpr ⟨he, hz⟩, rfl⟩)
      rcases hs e with hn | hz' | hp
      · simp [room, hn] at hroom
        simp only [g, hn, Int.mul_neg, Int.mul_one]
        omega
      · exact False.elim (hz hz')
      · simp [room, hp] at hroom
        simp only [g, hp, Int.mul_one]
        omega
  · funext v
    simp [g, G.balance_add_scaled, hb]
  · have hjm := ((mem_active j).mp hj).1
    have hjd := ((mem_active j).mp hj).2
    apply count_strict
    · intro e _ he
      by_cases hz : d e = 0
      · simpa [loose, g_fixed e hz] using he
      · simp [loose, (hd e hz).2]
    · refine ⟨j, List.mem_range.mpr hjm, ?_, by simp [loose, (hd j hjd).2]⟩
      have hSat : g j = lim j ∨ g j = -lim j := by
        rcases hs j with hn | hz | hp
        · right
          simp [room, hn] at hjt
          simp [g, hn, ← hjt]
          omega
        · exact False.elim (hjd hz)
        · left
          simp [room, hp] at hjt
          simp [g, hp, ← hjt]
          omega
      rcases hSat with hh | hh
      · simp [loose, hh, Int.emod_eq_zero_of_dvd (hl j hjm)]
      · simp [loose, hh, Int.emod_eq_zero_of_dvd (Int.dvd_neg.mpr (hl j hjm))]

private theorem forest_in_box (G : TransferGraph n m) (caps : Nat → Nat) (lim : Nat → Int)
    (hl : ∀ e < m, (caps e : Int) ∣ lim e) (f : Nat → Int) (hf : InBox m lim f) :
    ∃ g, InBox m lim g ∧ G.balance g = G.balance f ∧
      G.IsForest (fun e => g e % (caps e : Int) ≠ 0) := by
  classical
  induction h : (List.range m).countP (loose caps f) using Nat.strongRecOn generalizing f with
  | ind k ih =>
    by_cases hs : G.IsForest (fun e => f e % (caps e : Int) ≠ 0)
    · exact ⟨f, hf, rfl, hs⟩
    · simp only [TransferGraph.IsForest, Classical.not_forall] at hs
      obtain ⟨d, hd, hu, hb, e, he⟩ := hs
      obtain ⟨g, hg, hg', hlt⟩ := push_cycle G caps lim f d hl hf hd hu hb ⟨e, he⟩
      obtain ⟨z, hz, hz', hzF⟩ := ih _ (h ▸ hlt) g hg rfl
      exact ⟨z, hz, hz'.trans hg', hzF⟩

theorem forest_representative (G : TransferGraph n m) (caps : Nat → Nat)
    (hc : ∀ e < m, 0 < caps e) (f : Nat → Int) :
    ∃ g, G.balance g = G.balance f ∧
      (∀ e < m, ceilRuns (g e).natAbs (caps e) ≤ ceilRuns (f e).natAbs (caps e)) ∧
      G.IsForest (fun e => g e % (caps e : Int) ≠ 0) := by
  let lim (e : Nat) := (caps e : Int) * (ceilRuns (f e).natAbs (caps e) : Int)
  have hf : InBox m lim f := by
    intro e he
    have hdiv := Nat.div_add_mod ((f e).natAbs + caps e - 1) (caps e)
    have hrem := Nat.mod_lt ((f e).natAbs + caps e - 1) (hc e he)
    have ha : (f e).natAbs ≤ caps e * ceilRuns (f e).natAbs (caps e) := by
      unfold ceilRuns
      omega
    have hlo := Int.le_natAbs (a := -(f e))
    have hhi := Int.le_natAbs (a := f e)
    rw [Int.natAbs_neg] at hlo
    have hu : ((f e).natAbs : Int) ≤ lim e := by
      dsimp [lim]
      exact_mod_cast ha
    omega
  obtain ⟨g, hg, hb, hforest⟩ := forest_in_box G caps lim (fun e _ => ⟨_, rfl⟩) f hf
  refine ⟨g, hb, ?_, hforest⟩
  intro e he
  apply ceilRuns_le_of_le_mul (hc e he)
  rw [Nat.mul_comm]
  have ⟨hlo, hhi⟩ := hg e he
  have hh : ((g e).natAbs : Int) ≤ lim e := by
    by_cases hs : 0 ≤ g e
    · simpa [Int.natAbs_of_nonneg hs] using hhi
    · have hs' : 0 ≤ -g e := by omega
      rw [← Int.natAbs_neg, Int.natAbs_of_nonneg hs']; omega
  dsimp [lim] at hh
  exact_mod_cast hh

end LeanProofs.Research.CausalFiniteInverse
