import LeanProofs.Research.PrimitiveCRT.Projection

namespace LeanProofs.Research.PrimitiveCRT

private theorem two_levels {p q x : Nat} (hpq : p < q) (hx : x < p+q) :
    x = x%q ∨ x = x%q+q := by
  by_cases h : x < q
  · exact Or.inl (Nat.mod_eq_of_lt h).symm
  · right
    rw [Nat.mod_eq_sub_mod (by omega : q ≤ x), Nat.mod_eq_of_lt (by omega)]
    omega

private theorem column_pair {p q a b : Nat} (hpq : p < q) (ha : a < p+q) (hb : b < p+q)
    (ne : a ≠ b) (eq : a%q = b%q) :
    a%q < p ∧ ((a = a%q ∧ b = a%q+q) ∨ (a = a%q+q ∧ b = a%q)) := by
  have ea := two_levels hpq ha
  have eb := two_levels hpq hb
  rw [← eq] at eb
  rcases ea with l | l <;> rcases eb with r | r <;> omega

private theorem no_two_steps {p q a : Nat} (co : Nat.Coprime p q) (hp : 2 < p)
    (ha : a < p) : (a + q + q)%p ≠ a := by
  obtain ⟨s,hs⟩ := row_surj co ha
  intro e
  have h : row p q (s.val+0) = row p q (s.val+2) := by
    simp [row_add, hs, show 2*q=q+q by omega, ← Nat.add_assoc, e]
  have := row_shift_inj co (by omega : 0 < p) hp h
  omega

theorem two_lower {p q n : Nat} (co : Nat.Coprime p q) (hp : 2 < p)
    (hpq : p < q) (C : SiteCycle p q n 2) : p+q < n := by
  apply Nat.lt_of_not_ge
  intro hn
  let a := C.A 0 % q
  let b := C.A 1 % q
  have pair (i : Fin 2) := column_pair hpq (Nat.lt_of_lt_of_le (C.boundA i) hn)
    (Nat.lt_of_lt_of_le (C.boundB i) hn) (show C.A i ≠ C.B i by
      intro e
      exact next_ne_self (by decide : 2 ≤ 2) i (C.rowInj _ _ (by rw [← C.rowNext, ← e])))
    (C.colMatch i)
  have e0 : C.B 0 % p = C.A 1 % p := C.rowNext 0
  have e1 : C.B 1 % p = C.A 0 % p := C.rowNext 1
  obtain ⟨ha,shape0⟩ := pair 0
  obtain ⟨hb,shape1⟩ := pair 1
  change a < p at ha
  change b < p at hb
  change (C.A 0 = a ∧ C.B 0 = a+q) ∨ (C.A 0 = a+q ∧ C.B 0 = a) at shape0
  change (C.A 1 = b ∧ C.B 1 = b+q) ∨ (C.A 1 = b+q ∧ C.B 1 = b) at shape1
  have unequal : a ≠ b := fun h => (by decide : (0 : Fin 2) ≠ 1) (C.colInj 0 1 h)
  have contra (u : (a+q)%p = b) (v : (b+q)%p = a) : False := by
    apply no_two_steps co hp ha
    rw [← Nat.mod_add_mod, u, v]
  rcases shape0 with ⟨eA,eB⟩ | ⟨eA,eB⟩ <;> rcases shape1 with ⟨eC,eD⟩ | ⟨eC,eD⟩ <;>
    rw [eB,eC] at e0 <;> rw [eD,eA] at e1 <;>
    simp only [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at e0 e1 <;>
    first | exact unequal e0 | exact unequal e1.symm | exact contra e0 e1 | exact contra e1.symm e0.symm

private def rectangle {p q : Nat} (co : Nat.Coprime p q) (hp : 2 < p)
    (hpq : p < q) : SiteCycle p q (p+q+1) 2 := by
  let A (i : Fin 2) := if i.val = 0 then 0 else p+q
  let B (i : Fin 2) := if i.val = 0 then q else p
  have i01 (i : Fin 2) : i = 0 ∨ i = 1 := by
    have hi := i.isLt
    by_cases h : i.val=0
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (show i.val=1 by omega))
  have nz : q%p ≠ 0 := by
    intro e
    have d := Nat.dvd_of_mod_eq_zero e
    exact Nat.not_lt.mpr (Nat.le_of_eq (co.eq_one_of_dvd d)) (by omega)
  have hp0 : 0 < p := by omega
  refine ⟨by decide,A,B,?_,?_,?_,?_,?_,?_⟩
  · intro i; rcases i01 i with rfl|rfl <;> simp [A] <;> omega
  · intro i; rcases i01 i with rfl|rfl <;> simp [B] <;> omega
  · intro i; rcases i01 i with rfl|rfl <;> simp [A,B]
  · intro i; rcases i01 i with rfl|rfl <;> simp [A,B,next]
  · intro i j; rcases i01 i with rfl|rfl <;> rcases i01 j with rfl|rfl <;>
      simp [A, nz, Ne.symm nz]
  · intro i j; rcases i01 i with rfl|rfl <;> rcases i01 j with rfl|rfl <;>
      simp [A,Nat.mod_eq_of_lt hpq, Nat.ne_of_gt hp0, Nat.ne_of_lt hp0]

theorem two_iff {p q n : Nat} (co : Nat.Coprime p q) (hp : 2 < p) (hpq : p < q) :
    Nonempty (SiteCycle p q n 2) ↔ p+q < n := by
  constructor
  · rintro ⟨C⟩; exact two_lower co hp hpq C
  · intro hn; exact ⟨(rectangle co hp hpq).weaken hn⟩

end LeanProofs.Research.PrimitiveCRT
