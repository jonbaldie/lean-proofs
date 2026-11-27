import LeanProofs.Research.PrimitiveCRT.Arithmetic
import LeanProofs.Research.PrimitiveCRT.Model
import LeanProofs.Research.PrimitiveCRT.Chord

namespace LeanProofs.Research.PrimitiveCRT

open _root_.PrimitiveCRT.Chord

def marked (p q r : Nat) (x : Fin p) : Prop := row p q x.val < r

def SiteCycle.weaken (C : SiteCycle p q n k) (hn : n ≤ m) : SiteCycle p q m k :=
  { C with boundA := fun i => Nat.lt_of_lt_of_le (C.boundA i) hn
           boundB := fun i => Nat.lt_of_lt_of_le (C.boundB i) hn }

theorem next_ne_self {k : Nat} (hk : 2 ≤ k) (i : Fin k) : next (by omega) i ≠ i := by
  intro he
  have := congrArg Fin.val he
  change (i.val + 1) % k = i.val at this
  have hi := i.isLt
  by_cases h : i.val + 1 < k
  · rw [Nat.mod_eq_of_lt h] at this
    omega
  · have he : i.val + 1 = k := by omega
    simp [he] at this
    omega

private theorem level {a q : Nat} (_hq : 0 < q) (ha : a < 3*q) :
    a = a%q ∨ a = a%q+q ∨ a = a%q+2*q := by
  by_cases h : a < q
  · exact .inl (Nat.mod_eq_of_lt h).symm
  · rw [Nat.mod_eq_sub_mod (by omega : q ≤ a)]
    by_cases h' : a-q < q
    · rw [Nat.mod_eq_of_lt h']
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : q ≤ a-q), Nat.mod_eq_of_lt (by omega)]
      omega

private theorem forward_of_lt {p q r a b : Nat} {x y : Fin p}
    (co : Nat.Coprime p q) (hpq : p < q) (hr : r ≤ p) (hb : b < 2*q+r)
    (hab : a < b) (hc : a % q = b % q)
    (hx : row p q x.val = a % p) (hy : row p q y.val = b % p) :
    Forward (marked p q r) x y := by
  have la := level (q := q) (by omega) (by omega : a < 3*q)
  have lb := level (q := q) (by omega) (by omega : b < 3*q)
  rw [← hc] at lb
  have diff : b = a+q ∨ b = a+2*q := by
    rcases la with h|h|h <;> rcases lb with hh|hh|hh <;> omega
  have shift (d : Nat) (hd : b = a+d*q) : y = advance x d := by
    apply Fin.ext
    apply row_inj co y.isLt (advance x d).isLt
    change row p q y.val = row p q ((x.val+d)%p)
    rw [row_mod, row_add, hx, Nat.mod_add_mod, ← hd, hy]
  rcases diff with h|h
  · exact Or.inl (shift 1 (by simpa using h))
  · refine Or.inr ⟨?_,shift 2 h⟩
    change row p q x.val < r
    rw [hx]
    have := Nat.mod_le a p
    omega

theorem SiteCycle.project {p q r k : Nat} (C : SiteCycle p q (2*q+r) k)
    (co : Nat.Coprime p q) (hpq : p < q) (hr : r ≤ p) (hk : 2 ≤ k)
    (hp : 0 < p) :
    ∃ x : Fin k → Fin p, (∀ i j, x i = x j → i = j) ∧
      ∀ i, Edge (marked p q r) (x i) (x (advance i 1)) := by
  have cover (i : Fin k) := row_surj co (Nat.mod_lt (C.A i) hp)
  let x (i : Fin k) := Classical.choose (cover i)
  have hx (i : Fin k) : row p q (x i).val = C.A i % p := Classical.choose_spec (cover i)
  have inj (i j : Fin k) (h : x i = x j) : i = j :=
    C.rowInj _ _ (by rw [← hx, ← hx, h])
  refine ⟨x,inj,fun i => ?_⟩
  have hnext : row p q (x (advance i 1)).val = C.B i % p :=
    (hx _).trans (C.rowNext i).symm
  have hne : C.A i ≠ C.B i := by
    intro h
    exact next_ne_self hk i (C.rowInj _ _ (by rw [← C.rowNext, ← h]))
  by_cases h : C.A i < C.B i
  · exact Or.inl (forward_of_lt co hpq hr (C.boundB i) h (C.colMatch i) (hx i) hnext)
  · exact Or.inr (forward_of_lt co hpq hr (C.boundA i) (by omega) (C.colMatch i).symm hnext (hx i))

end LeanProofs.Research.PrimitiveCRT
