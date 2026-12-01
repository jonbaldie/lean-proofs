import LeanProofs.Research.GaugePhase.Model

namespace LeanProofs.GaugePhase.BoundsGeometry

variable {n m : Nat} {G : Graph n} {α ρ : Rat}

theorem total_congr {f g : Cells n → Rat} (h : ∀ i, f i = g i) : total f = total g :=
  congrArg total (funext h)

private theorem sum_add (xs : List ι) (f g : ι → Rat) :
    sum xs (fun i => f i + g i) = sum xs f + sum xs g := by
  induction xs with
  | nil => simp [sum, Rat.add_zero]
  | cons i xs ih =>
    simp only [sum, List.map_cons, List.sum_cons] at ih ⊢
    grind

theorem total_add (f g : Cells n → Rat) :
    total (fun i => f i + g i) = total f + total g :=
  sum_add _ f g

theorem total_sub (f g : Cells n → Rat) :
    total (fun i => f i - g i) = total f - total g := by
  have h := total_add (fun i => f i - g i) g
  rw [total_congr (g := f) (fun _ => by grind)] at h
  grind

private theorem sum_mul (xs : List ι) (a : Rat) (f : ι → Rat) :
    sum xs (fun i => a * f i) = a * sum xs f := by
  induction xs with
  | nil => simp [sum]
  | cons i xs ih =>
    simp only [sum, List.map_cons, List.sum_cons] at ih ⊢
    grind

theorem total_mul (a : Rat) (f : Cells n → Rat) :
    total (fun i => a * f i) = a * total f :=
  sum_mul _ a f

theorem total_div (a : Rat) (f : Cells n → Rat) :
    total (fun i => f i / a) = total f / a := by
  simp only [Rat.div_def]
  rw [total_congr (g := fun i => a⁻¹ * f i) (fun _ => by grind), total_mul]
  grind

theorem total_zero : (total fun _ : Cells n => 0) = 0 := by
  simpa using total_mul (n := n) 0 (fun _ => 0)

theorem total_le {f g : Cells n → Rat} (h : ∀ i, f i ≤ g i) : total f ≤ total g := by
  unfold total
  induction List.finRange n with
  | nil => simp [sum]
  | cons i xs ih =>
    simp only [sum, List.map_cons, List.sum_cons] at ih ⊢
    have hi := h i
    grind

private theorem sum_single {ι : Type} [DecidableEq ι] (xs : List ι) (hxs : xs.Nodup)
    (i : ι) (a : Rat) :
    (sum xs fun j => if j = i then a else 0) = if i ∈ xs then a else 0 := by
  induction xs with
  | nil => simp [sum]
  | cons j xs ih =>
    have ⟨hn, ht⟩ := List.nodup_cons.mp hxs
    simp only [sum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih ht]
    by_cases hji : j = i
    · subst j
      simp [hn, Rat.add_zero]
    · simp [hji, Ne.symm hji, Rat.zero_add]

theorem total_single (i : Cells n) (a : Rat) :
    (total fun j => if j = i then a else 0) = a := by
  simpa only [total, List.mem_finRange, ite_true] using
    sum_single (List.finRange n) (List.nodup_finRange n) i a

private theorem sum_swap (xs : List ι) (f : ι → Cells n → Rat) :
    total (fun j => sum xs (fun i => f i j)) = sum xs (fun i => total (f i)) := by
  induction xs with
  | nil => simpa only [sum, List.map_nil, List.sum_nil] using total_zero (n := n)
  | cons i xs ih =>
    change total (fun j => f i j + sum xs (fun k => f k j)) =
      total (f i) + sum xs (fun k => total (f k))
    rw [total_add, ih]

theorem dot_comm (metric u v : Displ m) : dot metric u v = dot metric v u :=
  total_congr fun _ => by grind

theorem dot_add (metric u v w : Displ m) :
    dot metric u (vadd v w) = dot metric u v + dot metric u w := by
  unfold dot
  rw [← total_add]
  exact total_congr fun i => by simp only [vadd]; grind

theorem dot_sub (metric u v w : Displ m) :
    dot metric u (vsub v w) = dot metric u v - dot metric u w := by
  unfold dot
  rw [← total_sub]
  exact total_congr fun i => by simp only [vsub]; grind

private theorem dot_smul (metric u v : Displ m) (a : Rat) :
    dot metric u (vmul a v) = a * dot metric u v := by
  unfold dot
  rw [← total_mul]
  exact total_congr fun i => by simp only [vmul]; grind

private theorem dot_vsum (metric u : Displ m) (v : Cells n → Displ m) :
    dot metric u (vsum v) = total (fun i => dot metric u (v i)) := by
  unfold dot
  calc
    _ = total (fun j => total (fun i => metric j * u j * v i j)) :=
      total_congr fun j => (total_mul (metric j * u j) (fun i => v i j)).symm
    _ = _ := sum_swap _ _

theorem norm_add (metric u v : Displ m) :
    normSq metric (vadd u v) = normSq metric u + 2 * dot metric u v + normSq metric v := by
  simp only [normSq, dot_add]
  rw [dot_comm metric (vadd u v) u, dot_comm metric (vadd u v) v, dot_add, dot_add,
    dot_comm metric v u]
  grind

theorem norm_sub (metric u v : Displ m) :
    normSq metric (vsub u v) = normSq metric u - 2 * dot metric u v + normSq metric v := by
  simp only [normSq, dot_sub]
  rw [dot_comm metric (vsub u v) u, dot_comm metric (vsub u v) v, dot_sub, dot_sub,
    dot_comm metric v u]
  grind

theorem norm_nonneg (metric u : Displ m) (h : ∀ j, 0 ≤ metric j) : 0 ≤ normSq metric u := by
  rw [← total_zero (n := m)]
  apply total_le
  intro i
  change 0 ≤ metric i * u i * u i
  rw [Rat.mul_assoc]
  apply Rat.mul_nonneg (h i)
  simpa only [Lean.Grind.Semiring.pow_two] using (Lean.Grind.OrderedRing.sq_nonneg (a := u i))

def synth (E : Elastic G m α ρ) (s : Pattern n) (c : Cells n → Rat) : Displ m :=
  vsum fun i => vmul (if s i then c i else 0) (E.mode i)

theorem dot_synth (E : Elastic G m α ρ) (s : Pattern n) (c : Cells n → Rat) (u : Displ m) :
    dot E.metric u (synth E s c) =
      total (fun i => if s i then c i * dot E.metric (E.mode i) u else 0) := by
  unfold synth
  rw [dot_vsum]
  apply total_congr
  intro i
  rw [dot_smul, dot_comm E.metric u (E.mode i)]
  cases s i <;> simp [Rat.zero_mul]

theorem synth_response (E : Elastic G m α ρ) (s : Pattern n) (c : Cells n → Rat)
    (i : Cells n) (h : ∀ j, s j = true → j ≠ i → G.adj j i = false) :
    dot E.metric (E.mode i) (synth E s c) = if s i then c i * (α * E.scale i) else 0 := by
  rw [dot_synth]
  rw [← total_single i (if s i then c i * (α * E.scale i) else 0)]
  apply total_congr
  intro j
  by_cases hji : j = i
  · subst j
    simp only [ite_true]
    rw [show dot E.metric (E.mode i) (E.mode i) = α * E.scale i from E.leverage i]
  · simp only [hji, ite_false]
    cases hj : s j with
    | false => simp
    | true => simp [Rat.mul_zero, E.orthogonal j i hji (h j hj hji)]

theorem synth_on (E : Elastic G m α ρ) {s : Pattern n} (hs : G.Independent s)
    (c : Cells n → Rat) (i : Cells n) (hi : s i = true) :
    dot E.metric (E.mode i) (synth E s c) = c i * (α * E.scale i) := by
  have h : ∀ j, s j = true → j ≠ i → G.adj j i = false := by
    intro j hj _
    cases ha : G.adj j i with
    | false => rfl
    | true => exact (hs j i ha hj hi).elim
  simp only [synth_response E s c i h, hi, ite_true]

end LeanProofs.GaugePhase.BoundsGeometry
