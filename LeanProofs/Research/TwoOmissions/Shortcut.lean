import LeanProofs.Research.TwoOmissions.Lower

namespace TwoOmissions

private theorem nonzeroPreimage (A : Automaton n) (y : Q n) (h : y.val ≠ 0) :
    ∃ x, A.a x = y := by
  by_cases ht : y = A.t
  · exact ⟨A.p, (pImage A).trans ht.symm⟩
  · obtain ⟨x, he, _⟩ := A.single y h ht
    exact ⟨x, he⟩

private theorem oneLetter {A : Automaton n} {H : Q n → Prop} (h : Reach A k H)
    (hk : k ≤ 1) : (∀ y, ¬ H y) ∨ (k = 1 ∧ ∀ y, H y → y.val = 0) := by
  cases h with
  | start => exact .inl (fun _ => id)
  | @a l G hr =>
    have hl : l = 0 := by omega
    subst l
    cases hr
    refine .inr ⟨rfl, fun y hy => ?_⟩
    apply Classical.byContradiction
    intro hn
    obtain ⟨x, hx⟩ := nonzeroPreimage A y hn
    exact hy x hx
  | @b l G hr =>
    have hl : l = 0 := by omega
    subst l
    cases hr
    left
    intro y hy
    obtain ⟨x, hx⟩ := rot_surj y 1
    exact hy x hx

private theorem twoLetters {A : Automaton n} {H : Q n → Prop} (hn : 2 ≤ n)
    (h : Reach A k H) (hk : k ≤ 2) :
    (∀ y, ¬ H y) ∨ (1 ≤ k ∧ H (zero A)) ∨ (k = 2 ∧ ∀ y, H y → y.val = 1) := by
  cases h with
  | start => exact .inl (fun _ => id)
  | a => exact .inr (.inl ⟨by omega, stepA_zero A _⟩)
  | @b l G hr =>
    rcases oneLetter hr (by omega) with hempty | ⟨hl, hzero⟩
    · left
      intro y hy
      obtain ⟨x, hx⟩ := rot_surj y 1
      exact hempty x (hy x hx)
    · refine .inr (.inr ⟨by omega, fun y hy => ?_⟩)
      obtain ⟨x, rfl⟩ := rot_surj y 1
      have hx := hzero x (hy x rfl)
      simp [rot, hx, Nat.mod_eq_of_lt (show 1 < n by omega)]

private theorem forwardShortcut {m : Nat} (hm : 4 ≤ m) {A : Automaton (2*m)}
    (hp : 2*m-4 ≤ A.p.val) (hq : 2*m-4 ≤ A.q.val) {r s : Q (2*m)}
    (hs : 2*m-4 ≤ s.val) (hsr : s.val < r.val)
    {l : Nat} {G : Q (2*m) → Prop} (h : Reach A l G) (cost : l+1+s.val ≤ r.val)
    (post : ∀ x, stepA A G x ↔ x.val = 0 ∨ x.val = r.val-s.val) :
    (s.val+2 ≤ r.val ∧ (A.a (zero A)).val = r.val-s.val) ∨
    (s.val+3 = r.val ∧ (A.a ⟨1, by omega⟩).val = 3) := by
  have hrlt := r.isLt
  let d : Q (2*m) := ⟨r.val-s.val, by omega⟩
  have hd : d.val ≠ 0 := by dsimp [d]; omega
  obtain ⟨z, hz⟩ := nonzeroPreimage A d hd
  have hg : G z := (post d).mpr (.inr rfl) z hz
  rcases twoLetters (by omega) h (by omega) with emptyG | ⟨hl, h0⟩ | ⟨hl, h1⟩
  · exact (emptyG z hg).elim
  · have ht : A.a (zero A) ≠ A.t := by
      intro e
      rcases (A.dup _).mp e with he | he <;> have hnv := congrArg Fin.val he <;>
        dsimp [zero] at hnv <;> omega
    have hz0 : stepA A G (A.a (zero A)) := fun x hx => uniqueInput ht hx ▸ h0
    refine .inl ⟨by omega, ?_⟩
    exact ((post _).mp hz0).resolve_left (A.miss _)
  · have hval : z = ⟨1, by omega⟩ := Fin.ext (h1 z hg)
    have hnum : r.val-s.val = 3 := by omega
    exact .inr ⟨by omega, hval ▸ (congrArg Fin.val hz).trans hnum⟩

private theorem directShortcut {m : Nat} {A : Automaton (2*m)} {r s z : Q (2*m)}
    (hzp : z ≠ A.p) (hzq : z ≠ A.q) (hsr : s.val < r.val)
    (hz : (A.a z).val = r.val-s.val) :
    Reach A (2+z.val+s.val) (pair r s) := by
  have e₁ : rot (zero A) s.val = s := Fin.ext (by simp [rot, zero, Nat.mod_eq_of_lt s.isLt])
  have e₂ : rot (A.a z) s.val = r := by
    apply Fin.ext
    simp only [rot, hz, Nat.sub_add_cancel (Nat.le_of_lt hsr), Nat.mod_eq_of_lt r.isLt]
  have h := rotatePair (j := s.val) (pairReach A z hzp hzq)
  rw [e₁, e₂] at h
  exact (show pair s r = pair r s from funext fun _ => propext or_comm) ▸ h

/-- Among the four highest residues, an early pair has a one-letter or
two-letter prefix before its last singular letter. -/
theorem earlyPair_iff {m : Nat} (hm : 4 ≤ m) (A : Automaton (2*m))
    (hp : 2*m-4 ≤ A.p.val) (hq : 2*m-4 ≤ A.q.val) (r s : Q (2*m))
    (_hr : 2*m-4 ≤ r.val) (hs : 2*m-4 ≤ s.val) (hne : r ≠ s) :
    (∃ k ≤ r.val, Reach A k (pair r s)) ↔
      (s.val+2 ≤ r.val ∧ (A.a (zero A)).val = r.val-s.val) ∨
      (s.val+3 = r.val ∧ (A.a ⟨1, by omega⟩).val = 3) := by
  have hval : r.val ≠ s.val := fun h => hne (Fin.ext h)
  constructor
  · rintro ⟨k, hk, h⟩
    by_cases hrs : r.val < s.val
    · obtain ⟨_, _, _, hpre | hpre⟩ := pairPredecessor hrs h <;> have := hpre.1 <;> omega
    · have h' : Reach A k (pair s r) := (show pair r s = pair s r from funext fun _ => propext or_comm) ▸ h
      have hsr : s.val < r.val := by omega
      obtain ⟨l, G, hl, ⟨hcost, hpost⟩ | ⟨hcost, _⟩⟩ := pairPredecessor hsr h'
      · exact forwardShortcut hm hp hq hs hsr hl (by omega) hpost
      · omega
  · rintro (⟨hc, he⟩ | ⟨hc, he⟩)
    · have pn : zero A ≠ A.p := fun eq => by have := congrArg Fin.val eq; dsimp [zero] at this; omega
      have qn : zero A ≠ A.q := fun eq => by have := congrArg Fin.val eq; dsimp [zero] at this; omega
      exact ⟨_, by dsimp [zero]; omega, directShortcut pn qn (by omega) he⟩
    · let oneState : Q (2*m) := ⟨1, by omega⟩
      have pn : oneState ≠ A.p := fun eq => by have := congrArg Fin.val eq; dsimp [oneState] at this; omega
      have qn : oneState ≠ A.q := fun eq => by have := congrArg Fin.val eq; dsimp [oneState] at this; omega
      have hv : (A.a oneState).val = r.val-s.val := he.trans (by omega)
      exact ⟨_, by dsimp [oneState]; omega, directShortcut pn qn (by omega) hv⟩

end TwoOmissions
