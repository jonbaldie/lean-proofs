import Lean

namespace LeanProofs.TripleMoves

/-- Coefficient index `j + 2` is the amplitude at the triple starting at row index `j`. -/
def curvature (q : Nat → Int) (j : Nat) : Int := q j - 2 * q (j + 1) + q (j + 2)

def Padded (n : Nat) (q : Nat → Int) : Prop := ∀ i, i < 2 ∨ n ≤ i → q i = 0

def impulse (site : Nat) (s : Int) (i : Nat) : Int := if i = site then s else 0

def mass (q : Nat → Int) : Nat → Nat
  | 0 => 0
  | n + 1 => mass q n + (q n).natAbs

@[simp] theorem mass_zero (n : Nat) : mass (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [mass, ih]

theorem mass_update {p q : Nat → Int} {site n : Nat} (hs : site < n)
    (heq : ∀ i, i ≠ site → p i = q i) :
    mass p n + (q site).natAbs = mass q n + (p site).natAbs := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : site = n
    · subst site
      have same : ∀ m, m ≤ n → mass p m = mass q m := by
        intro m
        induction m with
        | zero => simp [mass]
        | succ m ih =>
          intro hm
          simp [mass, ih (by omega), heq m (by omega)]
      simp only [mass, same n (by omega)]
      omega
    · simp only [mass, heq n (by omega : n ≠ site)]
      have := ih (by omega)
      omega

/-- A legal unit step changes one coefficient whose triple fits in the row. -/
inductive CoeffPath (allowed : (Nat → Int) → Prop) (n : Nat) :
    Nat → (Nat → Int) → (Nat → Int) → Prop where
  | refl (h : allowed p) : CoeffPath allowed n 0 p p
  | step (h : allowed p) (lo : 2 ≤ site) (hi : site < n) (unit : s = 1 ∨ s = -1)
      (update : ∀ i, q i = p i + impulse site s i) (tail : CoeffPath allowed n k q r) :
      CoeffPath allowed n (k + 1) p r

theorem CoeffPath.append (hp : CoeffPath allowed n a p q) (hq : CoeffPath allowed n b q r) :
    CoeffPath allowed n (a + b) p r := by
  induction hp with
  | refl => simpa using hq
  | step h lo hi unit update _ ih =>
    have h' := CoeffPath.step h lo hi unit update (ih hq)
    simpa [Nat.add_right_comm] using h'

theorem CoeffPath.lowerBound (h : CoeffPath allowed n k p q) :
    mass (fun i => q i - p i) n ≤ k := by
  induction h with
  | refl => simp
  | @step p site s q k r _ _ hi unit update _ ih =>
    have heq := mass_update (p := fun i => r i - p i) (q := fun i => r i - q i) hi
      (by intro i hne; rw [update, impulse, ite_eq_right hne, Int.add_zero])
    have hsite : r site - p site = (r site - q site) + s := by
      have := update site
      simp [impulse] at this
      omega
    have htri := Int.natAbs_add_le (r site - q site) s
    have hu : s.natAbs = 1 := by rcases unit with h | h <;> simp [h]
    rw [hu, ← hsite] at htri
    change mass (fun i => r i - p i) n + (r site - q site).natAbs =
      mass (fun i => r i - q i) n + (r site - p site).natAbs at heq
    omega

theorem padded_unique {n : Nat} {p q : Nat → Int} (hp : Padded n p) (hq : Padded n q)
    (h : ∀ j, j < n → curvature p j = curvature q j) : p = q := by
  funext i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hs : i < 2 ∨ n ≤ i
    · rw [hp i hs, hq i hs]
    · have e := h (i - 2) (by omega)
      have e₁ := ih (i - 2) (by omega)
      have e₂ := ih (i - 2 + 1) (by omega)
      have e₃ : i - 2 + 2 = i := by omega
      simp only [curvature, e₁, e₂, e₃] at e
      omega

end LeanProofs.TripleMoves
