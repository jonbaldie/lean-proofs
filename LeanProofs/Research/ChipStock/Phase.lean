import Lean

namespace LeanProofs.Research.ChipStock

abbrev Item := Nat × Nat

def stock (items : List Item) (t : Nat) : Nat :=
  (items.map fun item => (t + item.2) % item.1).sum

structure Forbidden where
  period : Nat
  residue : Nat
  bounded : residue < period

private def series (p n t : Nat) : Nat :=
  ((List.range n).map fun q => (t + q) % p).sum

private theorem series_shift (p n t : Nat) :
    series p (n + 1) t = t % p + series p n (t + 1) := by
  simp [series, List.range_succ_eq_map, List.map_map, Function.comp_def,
    Nat.add_comm, Nat.add_left_comm]

private theorem series_period (p t : Nat) : series p p t = series p p 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h := series_shift p p t
    have h' : series p (p + 1) t = series p p t + t % p := by
      simp [series, List.range_succ]
    omega

private theorem series_zero (p : Nat) : series p p 0 = (List.range p).sum := by
  unfold series
  congr 1
  calc
    (List.range p).map (fun q => (0 + q) % p) = (List.range p).map id := by
      apply List.map_congr_left
      intro q hq
      rw [List.mem_range] at hq
      simp [Nat.mod_eq_of_lt hq]
    _ = _ := List.map_id _

def Forbidden.pivot (f : Forbidden) := f.period - 1 - f.residue

def Forbidden.items (f : Forbidden) : List Item :=
  (List.range f.period).map fun q => (f.period, if q = f.pivot then (q+1) % f.period else q)

def Forbidden.cap (f : Forbidden) := (List.range f.period).sum + 1

def Forbidden.penalty (f : Forbidden) (t : Nat) : Nat :=
  if t % f.period = f.residue then f.period else 0

private theorem replace_sum (p pivot t n : Nat) :
    let changed := ((List.range n).map fun q =>
      (t + (if q = pivot then (q+1) % p else q)) % p).sum
    changed + (if pivot < n then (t + pivot) % p else 0) =
      series p n t + (if pivot < n then (t + pivot + 1) % p else 0) := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, Nat.add_zero, series]
    by_cases hv : pivot = n
    · subst n
      simp only [Nat.lt_irrefl, Nat.lt_succ_self, ↓reduceIte, Nat.add_zero, series] at ih ⊢
      rw [Nat.add_mod_mod]
      simp only [Nat.add_assoc] at *
      omega
    · have hb : (pivot < n + 1) = (pivot < n) := propext (by omega)
      simp only [Ne.symm hv, ↓reduceIte, hb]
      unfold series at ih
      omega

private theorem pivot_detect (f : Forbidden) (t : Nat) :
    (t + f.pivot) % f.period = f.period - 1 ↔ t % f.period = f.residue := by
  have h := f.bounded
  have hlt := Nat.mod_lt t (by omega : 0 < f.period)
  rw [← Nat.mod_add_mod]
  unfold Forbidden.pivot
  by_cases hs : t % f.period + (f.period - 1 - f.residue) < f.period
  · rw [Nat.mod_eq_of_lt hs]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : f.period ≤ t % f.period + (f.period - 1 - f.residue)),
      Nat.mod_eq_of_lt (by omega : t % f.period + (f.period - 1 - f.residue) - f.period < f.period)]
    omega

private theorem tick (p s : Nat) (hp : 0 < p) :
    (s+1) % p + (if s % p = p - 1 then p else 0) = s % p + 1 := by
  have hs := Nat.mod_lt s hp
  rw [← Nat.mod_add_mod]
  split
  · rw [show s % p + 1 = p by omega, Nat.mod_self]
    simp
  · rw [Nat.mod_eq_of_lt (by omega : s % p + 1 < p), Nat.add_zero]

theorem stock_penalty (f : Forbidden) (t : Nat) :
    stock f.items t + f.penalty t = f.cap := by
  have hb := f.bounded
  have hv : f.pivot < f.period := by unfold Forbidden.pivot; omega
  have he := replace_sum f.period f.pivot t f.period
  simp only [hv, ↓reduceIte] at he
  have hstep := tick f.period (t + f.pivot) (by omega)
  simp only [pivot_detect] at hstep
  have hp : stock f.items t = ((List.range f.period).map fun q =>
      (t + (if q = f.pivot then (q+1) % f.period else q)) % f.period).sum := by
    simp [stock, Forbidden.items, List.map_map, Function.comp_def]
  rw [← hp, series_period, series_zero] at he
  unfold Forbidden.cap Forbidden.penalty
  omega

def compile (fs : List Forbidden) : List Item := fs.flatMap Forbidden.items

def cap (fs : List Forbidden) : Nat := (fs.map Forbidden.cap).sum

def Avoids (fs : List Forbidden) (t : Nat) : Prop :=
  ∀ f ∈ fs, t % f.period ≠ f.residue

private theorem stock_append (p q : List Item) (t : Nat) :
    stock (p ++ q) t = stock p t + stock q t := by simp [stock]

theorem stock_bound (fs : List Forbidden) (t : Nat) : stock (compile fs) t ≤ cap fs := by
  induction fs with
  | nil => simp [compile, stock, cap]
  | cons f fs ih =>
    have h := stock_penalty f t
    simp only [compile, List.flatMap_cons, stock_append, cap, List.map_cons, List.sum_cons] at *
    omega

theorem hits_iff (fs : List Forbidden) (t : Nat) : cap fs ≤ stock (compile fs) t ↔ Avoids fs t := by
  induction fs with
  | nil => simp [compile, stock, cap, Avoids]
  | cons f fs ih =>
    have h := stock_penalty f t
    have hbound := stock_bound fs t
    simp only [compile, List.flatMap_cons, stock_append, cap, List.map_cons, List.sum_cons] at *
    simp only [Avoids, List.mem_cons, forall_eq_or_imp]
    unfold Forbidden.penalty at h
    by_cases hb : t % f.period = f.residue
    · have hp : 0 < f.period := by have := f.bounded; omega
      simp only [hb, ↓reduceIte] at h
      simp [hb]
      omega
    · simp only [hb, ↓reduceIte, Nat.add_zero] at h
      rw [h, Nat.add_le_add_iff_left]
      exact ih.trans (by simp [Avoids, hb])

theorem compile_length (fs : List Forbidden) : (compile fs).length = (fs.map Forbidden.period).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [compile, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons] at ih ⊢
    simp [Forbidden.items, ih]

end LeanProofs.Research.ChipStock
