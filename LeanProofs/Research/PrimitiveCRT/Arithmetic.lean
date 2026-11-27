import Std

namespace LeanProofs.Research.PrimitiveCRT

def row (p q x : Nat) := x * q % p

theorem row_mod (p q x : Nat) : row p q (x % p) = row p q x :=
  Nat.mod_mul_mod ..

theorem row_add (p q x y : Nat) :
    row p q (x+y) = (row p q x + y*q) % p := by
  simp [row, Nat.add_mul, Nat.mod_add_mod]

private theorem mul_cancel_lt {p q a b : Nat} (co : Nat.Coprime p q)
    (hab : a < b) (hb : b < p) : row p q a ≠ row p q b := by
  intro heq
  obtain ⟨u,v,he⟩ := Nat.mod_eq_mod_iff.mp heq
  have h : (b-a)*q + v*p = u*p := by
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right q (Nat.le_of_lt hab)
    omega
  have hd : p ∣ (b-a)*q := (Nat.dvd_add_iff_left (Nat.dvd_mul_left p v)).mpr
    (h ▸ Nat.dvd_mul_left p u)
  have := Nat.le_of_dvd (by omega : 0 < b-a) (co.dvd_of_dvd_mul_right hd)
  omega

theorem row_inj {p q x y : Nat} (co : Nat.Coprime p q) (hx : x < p) (hy : y < p)
    (h : row p q x = row p q y) : x = y := by
  by_cases hlt : x < y
  · exact False.elim (mul_cancel_lt co hlt hy h)
  by_cases hgt : y < x
  · exact False.elim (mul_cancel_lt co hgt hx h.symm)
  omega

theorem row_shift_inj {p q s a b : Nat} (co : Nat.Coprime p q) (ha : a < p) (hb : b < p)
    (h : row p q (s+a) = row p q (s+b)) : a = b := by
  apply row_inj co ha hb
  apply Nat.mod_eq_mod_iff.mpr
  obtain ⟨u,v,hu⟩ := Nat.mod_eq_mod_iff.mp h
  simp only [Nat.add_mul] at hu
  exact ⟨u,v,by omega⟩

theorem row_surj {p q y : Nat} (co : Nat.Coprime p q) (hy : y < p) :
    ∃ x : Fin p, row p q x.val = y := by
  let f (i : Fin p) : Fin p := ⟨row p q i.val, Nat.mod_lt _ (by omega)⟩
  let ys := (List.finRange p).map f
  have hnodup : ys.Nodup := List.Pairwise.map f
    (fun (a b : Fin p) hn he => hn (Fin.ext (row_inj co a.isLt b.isLt (congrArg Fin.val he))))
    (List.nodup_finRange p)
  apply Classical.byContradiction
  intro hn
  have hmiss : (⟨y,hy⟩ : Fin p) ∉ ys := by
    intro hm
    obtain ⟨x,_,hx⟩ := List.mem_map.mp hm
    exact hn ⟨x,congrArg Fin.val hx⟩
  have hbound := (List.nodup_cons.mpr ⟨hmiss,hnodup⟩).length_le_of_subset
    (l₂ := List.finRange p) (fun _ _ => List.mem_finRange _)
  simp [ys] at hbound
  omega

end LeanProofs.Research.PrimitiveCRT
