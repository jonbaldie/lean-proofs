import LeanProofs.Research.GaugePhase.Graph

namespace LeanProofs.GaugePhase

theorem sum_congr {xs : List ι} {f g : ι → Rat} (h : ∀ i ∈ xs, f i = g i) :
    sum xs f = sum xs g := by
  unfold sum
  rw [List.map_congr_left h]

@[simp] theorem sum_nil (f : ι → Rat) : sum [] f = 0 := rfl

@[simp] theorem sum_cons (i : ι) (is : List ι) (f : ι → Rat) :
    sum (i :: is) f = f i + sum is f := rfl

@[simp] theorem sum_zero (xs : List ι) : sum xs (fun _ => 0) = 0 := by
  induction xs <;> simp_all [Rat.add_zero]

theorem sum_add (xs : List ι) (f g : ι → Rat) :
    sum xs (fun i => f i + g i) = sum xs f + sum xs g := by
  induction xs with
  | nil => simp [Rat.add_zero]
  | cons x xs ih => simp only [sum_cons, ih]; grind

theorem sum_sub (xs : List ι) (f g : ι → Rat) :
    sum xs (fun i => f i - g i) = sum xs f - sum xs g := by
  induction xs with
  | nil => change (0 : Rat) = 0 - 0; grind
  | cons x xs ih => simp only [sum_cons, ih]; grind

theorem sum_scale (xs : List ι) (r : Rat) (f : ι → Rat) :
    sum xs (fun i => r * f i) = r * sum xs f := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [sum_cons, ih]; grind

theorem sum_right_scale (xs : List ι) (r : Rat) (f : ι → Rat) :
    sum xs (fun i => f i * r) = sum xs f * r := by
  simpa [Rat.mul_comm] using sum_scale xs r f

theorem sum_le_sum {xs : List ι} {f g : ι → Rat} (h : ∀ x ∈ xs, f x ≤ g x) :
    sum xs f ≤ sum xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [sum_cons]
    have ha := h a (by simp)
    have hs := ih (fun i hi => h i (by simp [hi]))
    grind

theorem sum_nonneg {xs : List ι} {f : ι → Rat} (h : ∀ i ∈ xs, 0 ≤ f i) : 0 ≤ sum xs f := by
  simpa only [sum_zero] using sum_le_sum (f := fun _ => 0) h

theorem sum_swap (xs : List ι) (ys : List κ) (f : ι → κ → Rat) :
    sum xs (fun i => sum ys (f i)) = sum ys (fun j => sum xs (fun i => f i j)) := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [sum_cons, sum_add, ih]

theorem total_congr {f g : Cells n → Rat} (h : ∀ i, f i = g i) : total f = total g :=
  sum_congr fun i _ => h i

theorem total_le_total {f g : Cells n → Rat} (h : ∀ i, f i ≤ g i) : total f ≤ total g :=
  sum_le_sum fun i _ => h i

theorem total_nonneg {f : Cells n → Rat} (h : ∀ i, 0 ≤ f i) : 0 ≤ total f :=
  sum_nonneg fun i _ => h i

theorem total_add (f g : Cells n → Rat) : total (fun i => f i + g i) = total f + total g :=
  sum_add _ _ _

theorem total_sub (f g : Cells n → Rat) : total (fun i => f i - g i) = total f - total g :=
  sum_sub _ _ _

theorem total_scale (r : Rat) (f : Cells n → Rat) : total (fun i => r * f i) = r * total f :=
  sum_scale _ _ _

theorem total_right_scale (r : Rat) (f : Cells n → Rat) :
    total (fun i => f i * r) = total f * r := sum_right_scale _ _ _

theorem total_zero (n : Nat) : total (fun _ : Cells n => 0) = 0 := sum_zero _

theorem total_sum (xs : List ι) (f : Cells n → ι → Rat) :
    total (fun i => sum xs (f i)) = sum xs (fun j => total (fun i => f i j)) := sum_swap _ _ _

end LeanProofs.GaugePhase
