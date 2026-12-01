import LeanProofs.Research.RobustWindowCapacity.Transfer

namespace LeanProofs.Research.RobustWindowCapacity.Transfer

variable {α β : Type}

private theorem apply_add [Add β] (x y : α → β) (a : α) : (x + y) a = x a + y a := rfl
private theorem apply_sub [Sub β] (x y : α → β) (a : α) : (x - y) a = x a - y a := rfl

def sumOver (xs : List α) (f : α → Int) : Int := (xs.map f).sum

theorem sumOver_congr (xs : List α) {f g : α → Int}
    (h : ∀ a ∈ xs, f a = g a) : sumOver xs f = sumOver xs g := by
  unfold sumOver
  rw [List.map_congr_left h]

theorem sumOver_zero (xs : List α) : sumOver xs (fun _ => 0) = 0 := by
  induction xs <;> simp_all [sumOver]

theorem sumOver_add (xs : List α) (f g : α → Int) :
    sumOver xs (f + g) = sumOver xs f + sumOver xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (f a + g a) + sumOver xs (f + g) = (f a + sumOver xs f) + (g a + sumOver xs g)
    rw [ih]
    omega

theorem sumOver_sub (xs : List α) (f g : α → Int) :
    sumOver xs (f - g) = sumOver xs f - sumOver xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (f a - g a) + sumOver xs (f - g) = (f a + sumOver xs f) - (g a + sumOver xs g)
    rw [ih]
    omega

theorem sumOver_single [DecidableEq α] {xs : List α} (hn : xs.Nodup) (f : α → Int) (b : α) :
    sumOver xs (fun a => if a = b then f a else 0) = if b ∈ xs then f b else 0 := by
  induction xs with
  | nil => simp [sumOver]
  | cons a xs ih =>
    rcases List.nodup_cons.mp hn with ⟨ha, ht⟩
    simp only [sumOver, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih ht]
    by_cases h : a = b
    · subst a
      simp [ha]
    · simp [h, Ne.symm h]

structure Kernel (α : Type) where
  vertices : List α
  allowed : α → α → Bool
  cost : α → α → Nat

namespace Kernel

variable (K : Kernel α)

def coefficient (j : Nat) (x : State α) (a : α) : Int :=
  sumOver K.vertices fun b => if K.allowed a b && K.cost a b == j then x b else 0

def step (x : Series α) (i : Nat) (a : α) : Int :=
  sumOver K.vertices fun b => if K.allowed a b && K.cost a b ≤ i then x (i - K.cost a b) b else 0

theorem jet : Jet K.step (K.coefficient 0) (K.coefficient 1) := by
  constructor
  · intro x y
    funext i a
    change K.step (x - y) i a = K.step x i a - K.step y i a
    unfold step
    rw [← sumOver_sub]
    apply sumOver_congr
    intro b _
    simp only [apply_sub, Bool.and_eq_true, decide_eq_true_eq]
    split <;> simp [*]
  · intro x y
    funext a
    change K.coefficient 0 (x + y) a = K.coefficient 0 x a + K.coefficient 0 y a
    unfold coefficient
    rw [← sumOver_add]
    apply sumOver_congr
    intro b _
    simp only [apply_add, Bool.and_eq_true, beq_iff_eq]
    split <;> simp [*]
  · intro x y
    funext a
    change K.coefficient 0 (x - y) a = K.coefficient 0 x a - K.coefficient 0 y a
    unfold coefficient
    rw [← sumOver_sub]
    apply sumOver_congr
    intro b _
    simp only [apply_sub, Bool.and_eq_true, beq_iff_eq]
    split <;> simp [*]
  · intro x d hx i hi
    funext a
    change K.step x i a = 0
    calc
      _ = sumOver K.vertices (fun _ => 0) := by
        apply sumOver_congr
        intro b _
        split
        · rw [hx _ (by omega)]; rfl
        · rfl
      _ = _ := sumOver_zero _
  · intro x d hx
    funext a
    unfold step coefficient
    apply sumOver_congr
    intro b _
    by_cases h : K.allowed a b = true
    · simp only [h, Bool.true_and, decide_eq_true_eq, beq_iff_eq]
      by_cases hz : K.cost a b = 0
      · simp [hz]
      · rw [ite_eq_right hz]
        split
        · rw [hx _ (by omega)]; rfl
        · rfl
    · have hf : K.allowed a b = false := Bool.eq_false_iff.mpr h
      simp [hf]
  · intro x d hx
    funext a
    change K.step x (d+1) a = K.coefficient 0 (x (d+1)) a + K.coefficient 1 (x d) a
    unfold step coefficient
    rw [← sumOver_add]
    apply sumOver_congr
    intro b _
    simp only [apply_add]
    by_cases h : K.allowed a b = true
    · simp only [h, Bool.true_and, decide_eq_true_eq, beq_iff_eq]
      by_cases hz : K.cost a b = 0
      · simp [hz]
      · by_cases ho : K.cost a b = 1
        · simp [ho]
        · simp only [ite_eq_right hz, ite_eq_right ho, Int.zero_add]
          split
          · rw [hx _ (by omega)]; rfl
          · rfl
    · have hf : K.allowed a b = false := Bool.eq_false_iff.mpr h
      simp [hf]

def delta [DecidableEq α] (a : α) : State α := fun b => if b = a then 1 else 0

def seed [DecidableEq α] (a : α) : Series α := fun i => if i = 0 then delta a else 0

def closedCount [DecidableEq α] (d k : Nat) : Int :=
  sumOver K.vertices fun a => power K.step k (seed a) d a

def paths [DecidableEq α] (K : Kernel α) (target : α) : Nat → Nat → α → List (List α)
  | 0, d, a => if d = 0 ∧ a = target then [[]] else []
  | n+1, d, a => K.vertices.flatMap fun b =>
    if K.allowed a b && K.cost a b ≤ d then
      (paths K target n (d - K.cost a b) b).map (b :: ·)
    else []

theorem sumOver_length (xs : List α) (f : α → List β) :
    sumOver xs (fun a => Int.ofNat (f a).length) = Int.ofNat (xs.flatMap f).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change Int.ofNat (f a).length + sumOver xs (fun a => Int.ofNat (f a).length) =
      Int.ofNat (f a ++ xs.flatMap f).length
    rw [ih, List.length_append]
    exact (Int.natCast_add ..).symm

theorem power_counts_paths [DecidableEq α] (target : α) (k d : Nat) (a : α) :
    power K.step k (seed target) d a = Int.ofNat (K.paths target k d a).length := by
  induction k generalizing d a with
  | zero =>
    change seed target d a = _
    by_cases h : d = 0 <;> by_cases ha : a = target <;> simp [seed, delta, paths, h, ha] <;> rfl
  | succ k ih =>
    change K.step (power K.step k (seed target)) d a = _
    rw [step, paths, ← sumOver_length]
    apply sumOver_congr
    intro b _
    split <;> simp [*]

theorem closedCount_eq_length [DecidableEq α] (d k : Nat) :
    K.closedCount d k = Int.ofNat (K.vertices.flatMap fun a =>
      (K.paths a k d a).map (fun bs => (a, bs))).length := by
  unfold closedCount
  rw [← sumOver_length]
  apply sumOver_congr
  intro a _
  simp [power_counts_paths]

inductive Walk (K : Kernel α) (target : α) : α → List α → Nat → Prop
  | end_ : Walk K target target [] 0
  | add {a b : α} {bs : List α} {d : Nat} : b ∈ K.vertices → K.allowed a b = true →
      Walk K target b bs d → Walk K target a (b :: bs) (K.cost a b + d)

theorem mem_paths [DecidableEq α] (target : α) (k d : Nat) (a : α) (bs : List α) :
    bs ∈ K.paths target k d a ↔ bs.length = k ∧ K.Walk target a bs d := by
  induction k generalizing d a bs with
  | zero =>
    by_cases h : d = 0 ∧ a = target
    · obtain ⟨rfl, rfl⟩ := h
      cases bs <;> simp [paths, Walk.end_]
    · simp only [paths, ite_eq_right h, List.not_mem_nil, false_iff]
      rintro ⟨hl, hw⟩
      have : bs = [] := by simpa using hl
      subst bs
      cases hw
      exact h ⟨rfl, rfl⟩
  | succ k ih =>
    constructor
    · intro hh
      obtain ⟨b, hb, he⟩ := List.mem_flatMap.mp hh
      by_cases h : (K.allowed a b && decide (K.cost a b ≤ d)) = true
      · rw [ite_eq_left h] at he
        obtain ⟨cs, hc, rfl⟩ := List.mem_map.mp he
        obtain ⟨hl, hw⟩ := (ih _ _ _).mp hc
        obtain ⟨ha, hd⟩ : K.allowed a b = true ∧ K.cost a b ≤ d := by simpa using h
        refine ⟨by simp [hl], ?_⟩
        have ent := Walk.add hb ha hw
        rwa [show K.cost a b + (d - K.cost a b) = d by omega] at ent
      · rw [ite_eq_right h] at he
        exact (List.not_mem_nil he).elim
    · rintro ⟨hl, hw⟩
      cases hw with
      | end_ => simp at hl
      | @add a b cs e hb ha hc =>
        apply List.mem_flatMap.mpr
        refine ⟨b, hb, ?_⟩
        have h : (K.allowed a b && decide (K.cost a b ≤ K.cost a b + e)) = true :=
          by simp [ha]
        rw [ite_eq_left h, Nat.add_sub_cancel_left]
        exact List.mem_map.mpr ⟨cs, (ih _ _ _).mpr ⟨by simpa using hl, hc⟩, rfl⟩

theorem paths_nodup [DecidableEq α] (hv : K.vertices.Nodup) (target : α) (k d : Nat) (a : α) :
    (K.paths target k d a).Nodup := by
  induction k generalizing d a with
  | zero => simp only [paths]; split <;> simp
  | succ k ih =>
    rw [paths, List.Nodup, List.pairwise_flatMap]
    constructor
    · intro b _
      split
      · simpa [List.Nodup, List.pairwise_map] using ih (d - K.cost a b) b
      · exact .nil
    · apply List.Pairwise.imp _ hv
      intro b c hbc xs hx ys hy he
      subst ys
      split at hx <;> split at hy
      · obtain ⟨xs', _, hxs⟩ := List.mem_map.mp hx
        obtain ⟨ys', _, hys⟩ := List.mem_map.mp hy
        exact hbc (List.cons.inj (hxs.trans hys.symm)).1
      all_goals simp_all

def projectedTrace [DecidableEq α] (d : Nat) : Int :=
  sumOver K.vertices fun a =>
    power (fun y => K.coefficient 0 (K.coefficient 1 y)) d (K.coefficient 0 (delta a)) a

theorem difference_sum (xs : List α) (a : α → Nat → Int) (j k : Nat) :
    difference (fun n => sumOver xs (fun b => a b n)) j k =
      sumOver xs (fun b => difference (a b) j k) := by
  induction j generalizing k with
  | zero => rfl
  | succ j ih =>
    rw [difference, ih, ih, ← sumOver_sub]
    rfl

theorem closed_differences [DecidableEq α]
    (hp : ∀ x, K.coefficient 0 (K.coefficient 0 x) = K.coefficient 0 x)
    (d k : Nat) (hk : d < k) :
    difference (K.closedCount d) (d+1) k = 0 ∧
    difference (K.closedCount d) d k = K.projectedTrace d := by
  have h a := fixed_degree K.jet hp (fun y => y a) (fun _ _ => rfl) (seed a) d k hk
  unfold closedCount projectedTrace
  rw [difference_sum, difference_sum]
  constructor
  · rw [← sumOver_zero K.vertices]
    exact sumOver_congr _ fun a _ => (h a).1
  · exact sumOver_congr _ fun a _ => (h a).2

end Kernel
end LeanProofs.Research.RobustWindowCapacity.Transfer
