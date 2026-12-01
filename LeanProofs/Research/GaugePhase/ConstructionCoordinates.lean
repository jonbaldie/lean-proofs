import LeanProofs.Research.GaugePhase.Model

namespace LeanProofs.GaugePhase.Construction

private theorem total_ofFn (a : Fin n → Rat) : total a = (List.ofFn a).sum := by
  simp [total, sum, List.finRange, List.map_ofFn, Function.comp_def]

private theorem total_empty (a : Fin 0 → Rat) : total a = 0 := rfl

private theorem total_succ (a : Fin (n + 1) → Rat) :
    total a = a 0 + total (fun i => a i.succ) := by
  simp [total_ofFn]

@[simp] theorem total_zero (n : Nat) : total (fun _ : Fin n => (0 : Rat)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total_succ, ih, Rat.add_zero]

theorem total_mul (c : Rat) (a : Fin n → Rat) :
    total (fun i => c * a i) = c * total a := by
  induction n with
  | zero => simp [total_empty]
  | succ n ih => rw [total_succ, total_succ a, Rat.mul_add, ih]

theorem total_add (a b : Fin n → Rat) :
    total (fun i => a i + b i) = total a + total b := by
  induction n with
  | zero => simp only [total_empty, Rat.add_zero]
  | succ n ih =>
    rw [total_succ, total_succ a, total_succ b, ih (fun i => a i.succ) (fun i => b i.succ)]
    grind

theorem total_swap (a : Fin m → Fin n → Rat) :
    total (fun i => total (a i)) = total (fun j => total (fun i => a i j)) := by
  induction m with
  | zero => simp [total_empty]
  | succ m ih =>
    rw [total_succ, ih (fun i => a i.succ)]
    rw [← total_add]
    exact congrArg total (funext fun j => (total_succ (fun i => a i j)).symm)

theorem total_single (i : Fin n) (a : Fin n → Rat) :
    total (fun j => if j = i then a j else 0) = a i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [total_succ]
      simp [Fin.succ_ne_zero, Rat.add_zero]
    · rw [total_succ]
      simpa [Ne.symm (Fin.succ_ne_zero k), Rat.zero_add] using ih k (fun j => a j.succ)

theorem total_nonneg {a : Fin n → Rat} (h : ∀ i, 0 ≤ a i) : 0 ≤ total a := by
  induction n with
  | zero => simp only [total_empty, Rat.le_refl]
  | succ n ih =>
    rw [total_succ]
    exact Rat.add_nonneg (h 0) (ih (fun i => h i.succ))

theorem total_mono {a b : Fin n → Rat} (h : ∀ i, a i ≤ b i) : total a ≤ total b := by
  induction n with
  | zero => simp only [total_empty, Rat.le_refl]
  | succ n ih =>
    rw [total_succ, total_succ b]
    have := @ih (fun i => a i.succ) (fun i => b i.succ) (fun i => h i.succ)
    grind

private theorem total_join (z : Fin (m + n) → Rat) :
    total z = total (fun i => z (Fin.castAdd n i)) + total (fun j => z (Fin.natAdd m j)) := by
  simp only [total_ofFn]
  rw [List.ofFn_add (f := z), List.sum_append]
  rfl

/-- Consecutive rows of fixed width, including the empty grid. -/
private def blocks (width : Nat) : Nat → Nat
  | 0 => 0
  | rows + 1 => width + blocks width rows

private def gridIdx {width : Nat} : {rows : Nat} → Fin rows → Fin width → Fin (blocks width rows)
  | 0, i, _ => i.elim0
  | rows + 1, i, j =>
    Fin.cases (Fin.castAdd (blocks width rows) j)
      (fun r => Fin.natAdd width (gridIdx r j)) i

private def grid {width : Nat} : {rows : Nat} → (Fin rows → Fin width → Rat) →
    Fin (blocks width rows) → Rat
  | 0, _, k => k.elim0
  | _ + 1, b, k =>
    Fin.addCases (motive := fun _ => Rat) (b 0) (grid (fun i => b i.succ)) k

private theorem grid_entry (b : Fin rows → Fin width → Rat) (i j) :
    grid b (gridIdx i j) = b i j := by
  induction rows with
  | zero => exact i.elim0
  | succ rows ih =>
    refine Fin.cases ?_ (fun r => ?_) i
    · exact Fin.addCases_left ..
    · exact (Fin.addCases_right ..).trans (ih (fun i => b i.succ) r)

private theorem grid_cases {P : Fin (blocks width rows) → Prop}
    (h : ∀ i j, P (gridIdx i j)) (k) : P k := by
  induction rows with
  | zero => exact k.elim0
  | succ rows ih =>
    apply Fin.addCases (motive := P) _ _ k
    · intro j
      exact h 0 j
    · intro l
      exact @ih (fun u => P (Fin.natAdd width u)) (fun r j => h r.succ j) l

private theorem total_grid (z : Fin (blocks width rows) → Rat) :
    total z = total (fun i => total (fun j => z (gridIdx i j))) := by
  induction rows with
  | zero => rfl
  | succ rows ih =>
    refine (total_join (m := width) (n := blocks width rows) z).trans ?_
    rw [total_succ (fun i => total (fun j => z (gridIdx i j)))]
    rw [ih (fun k => z (Fin.natAdd width k))]
    rfl

/-- One private coordinate per vertex and one coordinate per ordered pair. -/
def dim (n : Nat) := n + blocks n n

def privateIdx (i : Fin n) : Fin (dim n) := Fin.castAdd (blocks n n) i

def edgeIdx (i j : Fin n) : Fin (dim n) := Fin.natAdd n (gridIdx i j)

def pack (a : Fin n → Rat) (b : Fin n → Fin n → Rat) : Displ (dim n) :=
  Fin.addCases (motive := fun _ => Rat) a (grid b)

@[simp] theorem pack_private (a : Fin n → Rat) (b : Fin n → Fin n → Rat) (i) :
    pack a b (privateIdx i) = a i := by simp [pack, privateIdx]

@[simp] theorem pack_edge (a : Fin n → Rat) (b : Fin n → Fin n → Rat) (i j) :
    pack a b (edgeIdx i j) = b i j := by simp [pack, edgeIdx, grid_entry]

theorem coord_cases {P : Fin (dim n) → Prop}
    (hp : ∀ i, P (privateIdx i)) (he : ∀ i j, P (edgeIdx i j)) (k) : P k :=
  Fin.addCases (motive := P) hp (fun l => grid_cases (P := fun j => P (Fin.natAdd n j)) he l) k

theorem total_coords (z : Displ (dim n)) :
    total z = total (fun i => z (privateIdx i)) + total (fun i => total (fun j => z (edgeIdx i j))) := by
  refine (total_join (m := n) (n := blocks n n) z).trans ?_
  rw [total_grid (fun k => z (Fin.natAdd n k))]
  rfl

theorem total_pack (a : Fin n → Rat) (b : Fin n → Fin n → Rat) :
    total (pack a b) = total a + total (fun i => total (b i)) := by
  rw [total_coords]
  simp

end LeanProofs.GaugePhase.Construction
