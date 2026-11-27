import LeanProofs.Research.PrimitiveCRT.Chord

namespace PrimitiveCRT.Chord

/-- Maximum run and trailing run in the first n positions of a Boolean sequence. -/
private def runScores (f : Nat → Bool) : Nat → Nat × Nat
  | 0 => (0,0)
  | n+1 =>
    let (best, tail) := runScores f n
    let tail' := if f n then tail+1 else 0
    (max best tail', tail')

private def EndsAt (f : Nat → Bool) (n t : Nat) :=
  t ≤ n ∧ ∀ j, n-t ≤ j → j < n → f j = true

private theorem end_step (f : Nat → Bool) (n t : Nat) :
    EndsAt f (n+1) (t+1) ↔ EndsAt f n t ∧ f n = true := by
  unfold EndsAt
  constructor
  · rintro ⟨bound,all⟩
    exact ⟨⟨by omega,fun j lo hi => all j (by omega) (by omega)⟩,all n (by omega) (by omega)⟩
  · rintro ⟨⟨bound,all⟩,last⟩
    refine ⟨by omega,fun j lo hi => ?_⟩
    by_cases e : j = n
    · simpa [e] using last
    · exact all j (by omega) (by omega)

private theorem suffix_spec (f : Nat → Bool) (n t : Nat) :
    t ≤ (runScores f n).2 ↔ EndsAt f n t := by
  induction n generalizing t with
  | zero => simp [runScores,EndsAt]
  | succ n ih =>
    cases t with
    | zero => simp [EndsAt]; omega
    | succ t =>
      rw [end_step, ← ih]
      cases h : f n <;> simp [runScores,h]

private theorem runScores_spec (f : Nat → Bool) (n t : Nat) :
    t ≤ (runScores f n).1 ↔ ∃ e, e ≤ n ∧ EndsAt f e t := by
  induction n with
  | zero => simp [runScores,EndsAt]
  | succ n ih =>
    have h : (runScores f (n+1)).1 = max (runScores f n).1 (runScores f (n+1)).2 := rfl
    rw [h,show ∀ a b : Nat, t ≤ max a b ↔ t ≤ a ∨ t ≤ b from fun a b => by omega,
      ih, suffix_spec]
    constructor
    · rintro (⟨e,he,hh⟩|hh)
      · exact ⟨e,by omega,hh⟩
      · exact ⟨_,Nat.le_refl _,hh⟩
    · rintro ⟨e,he,hh⟩
      by_cases le : e ≤ n
      · exact Or.inl ⟨_,le,hh⟩
      · exact Or.inr ((show e = n+1 by omega) ▸ hh)

def hasRun {p : Nat} (test : Fin p → Bool) (len : Nat) : Bool :=
  if hp : 0 < p then
    decide (len ≤ (runScores (fun j => test ⟨j%p,Nat.mod_lt j hp⟩) (p+len)).1)
  else false

theorem hasRun_spec {p len : Nat} (test : Fin p → Bool) :
    hasRun test len = true ↔ Run (fun x => test x = true) len := by
  by_cases hp : 0 < p
  · simp only [hasRun,dite_eq_left hp,decide_eq_true_eq,runScores_spec]
    constructor
    · rintro ⟨e,_,le,hits⟩
      refine ⟨⟨(e-len)%p,Nat.mod_lt _ hp⟩,fun t ht => ?_⟩
      have hit := hits (e-len+t) (by omega) (by omega)
      simpa [advance,Nat.mod_add_mod] using hit
    · rintro ⟨s,hits⟩
      refine ⟨s.val+len,by have := s.isLt; omega,by omega,fun j lo hi => ?_⟩
      have hit := hits (j-s.val) (by omega)
      have e : s.val+(j-s.val)=j := by omega
      simpa [advance,e] using hit
  · simp only [hasRun,dite_eq_right hp,Bool.false_eq_true,false_iff]
    rintro ⟨s,_⟩
    have := s.isLt
    omega

end PrimitiveCRT.Chord
