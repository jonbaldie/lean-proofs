import Std

namespace PrimitiveCRT.Chord

def advance {n : Nat} (x : Fin n) (d : Nat) : Fin n :=
  ⟨(x.val + d) % n, Nat.mod_lt _ (by have := x.isLt; omega)⟩

def coordinate {n : Nat} (origin x : Fin n) : Nat :=
  if origin.val ≤ x.val then x.val - origin.val else n + x.val - origin.val

private theorem wrap {a n : Nat} (h : a < n+n) :
    a % n = if a < n then a else a-n := by
  split <;> rename_i hc
  · exact Nat.mod_eq_of_lt hc
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem coordinate_lt {n : Nat} (o x : Fin n) : coordinate o x < n := by
  have := o.isLt
  have := x.isLt
  unfold coordinate
  split <;> omega

theorem advance_coordinate {n : Nat} (o x : Fin n) : advance o (coordinate o x) = x := by
  have := o.isLt
  have := x.isLt
  apply Fin.ext
  change (o.val + coordinate o x) % n = x.val
  rw [wrap (by have := coordinate_lt o x; omega)]
  unfold coordinate
  split <;> split <;> omega

theorem coordinate_advance {n : Nat} (o : Fin n) {d : Nat} (hd : d < n) :
    coordinate o (advance o d) = d := by
  have := o.isLt
  unfold coordinate advance
  simp only
  rw [wrap (by omega)]
  split <;> split <;> omega

theorem advance_add {n : Nat} (o : Fin n) (d e : Nat) :
    advance (advance o d) e = advance o (d+e) := by
  apply Fin.ext
  simp [advance, Nat.mod_add_mod, Nat.add_assoc]

theorem coordinate_step {n : Nat} (o x : Fin n) {d : Nat} (hd : d ≤ n) :
    coordinate o (advance x d) =
      if coordinate o x + d < n then coordinate o x + d else coordinate o x + d - n := by
  have hc := coordinate_lt o x
  conv => lhs; rw [← advance_coordinate o x, advance_add]
  split <;> rename_i h
  · exact coordinate_advance _ h
  · have he : advance o (coordinate o x + d) = advance o (coordinate o x + d - n) := by
      apply Fin.ext
      change (o.val + (coordinate o x + d)) % n = (o.val + (coordinate o x + d - n)) % n
      rw [show o.val + (coordinate o x + d) = o.val + (coordinate o x + d - n) + n by omega,
        Nat.add_mod_right]
    rw [he, coordinate_advance _ (by omega)]

def Forward {p : Nat} (marked : Fin p → Prop) (x y : Fin p) : Prop :=
  y = advance x 1 ∨ (marked x ∧ y = advance x 2)

def Edge {p : Nat} (marked : Fin p → Prop) (x y : Fin p) : Prop :=
  Forward marked x y ∨ Forward marked y x

def Run {p : Nat} (marked : Fin p → Prop) (length : Nat) : Prop :=
  ∃ start : Fin p, ∀ t, t < length → marked (advance start t)

def Separated {p : Nat} (marked : Fin p → Prop) (size : Nat) : Prop :=
  ∃ omitted : List (Fin p), omitted.Nodup ∧ omitted.length = size ∧
    ∀ y ∈ omitted, (∃ x, marked x ∧ advance x 1 = y) ∧ advance y 1 ∉ omitted

end PrimitiveCRT.Chord
