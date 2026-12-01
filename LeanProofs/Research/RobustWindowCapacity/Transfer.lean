import Lean

namespace LeanProofs.Research.RobustWindowCapacity.Transfer

abbrev State (α : Type) := α → Int
abbrev Series (α : Type) := Nat → State α

scoped instance {α β : Type} [OfNat β n] : OfNat (α → β) n := ⟨fun _ => OfNat.ofNat n⟩
scoped instance {α β : Type} [Add β] : Add (α → β) := ⟨fun x y i => x i + y i⟩
scoped instance {α β : Type} [Sub β] : Sub (α → β) := ⟨fun x y i => x i - y i⟩

def power (f : X → X) : Nat → X → X
  | 0, x => x
  | n + 1, x => f (power f n x)

theorem power_next (f : X → X) (n : Nat) (x : X) :
    power f n (f x) = power f (n + 1) x := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

def difference (a : Nat → Int) : Nat → Nat → Int
  | 0, k => a k
  | j + 1, k => difference a j (k + 1) - difference a j k

def Below (x : Series α) (d : Nat) : Prop := ∀ i, i < d → x i = 0

structure Jet (B : Series α → Series α) (P Q : State α → State α) : Prop where
  sub : ∀ x y, B (x - y) = B x - B y
  pAdd : ∀ x y, P (x + y) = P x + P y
  pSub : ∀ x y, P (x - y) = P x - P y
  lower : ∀ x d, Below x d → Below (B x) d
  head : ∀ x d, Below x d → B x d = P (x d)
  next : ∀ x d, Below x d → B x (d + 1) = P (x (d + 1)) + Q (x d)

def gain (B : Series α → Series α) (x : Series α) : Series α := B (B x) - B x

def response (P Q : State α → State α) (x : State α) : State α :=
  P (Q x) + Q (P x) - Q x

variable {α : Type} {B : Series α → Series α} {P Q : State α → State α}

theorem gain_below (h : Jet B P Q) (hp : ∀ x, P (P x) = P x) (hx : Below x d) :
    Below (gain B x) (d + 1) := by
  intro i hi
  by_cases hlt : i < d
  · have h₁ := h.lower x d hx
    have h₂ := h.lower (B x) d h₁
    change B (B x) i - B x i = 0
    rw [h₁ i hlt, h₂ i hlt]
    funext s
    exact Int.sub_self 0
  · have : i = d := by omega
    subst i
    change B (B x) d - B x d = 0
    rw [h.head _ _ (h.lower _ _ hx), h.head _ _ hx, hp]
    funext s
    exact Int.sub_self _

theorem gain_head (h : Jet B P Q) (hp : ∀ x, P (P x) = P x) (hx : Below x d) :
    gain B x (d + 1) = response P Q (x d) := by
  change B (B x) (d + 1) - B x (d + 1) = _
  rw [h.next _ _ (h.lower _ _ hx), h.next _ _ hx, h.head _ _ hx, h.pAdd, hp]
  funext s
  change P (x (d+1)) s + P (Q (x d)) s + Q (P (x d)) s -
      (P (x (d+1)) s + Q (x d) s) = P (Q (x d)) s + Q (P (x d)) s - Q (x d) s
  omega

theorem gain_power (h : Jet B P Q) (hp : ∀ x, P (P x) = P x) (x : Series α) (j : Nat) :
    Below (power (gain B) j x) j ∧
    power (gain B) j x j = power (response P Q) j (x 0) := by
  induction j with
  | zero => exact ⟨fun _ hi => by omega, rfl⟩
  | succ j ih =>
    refine ⟨gain_below h hp ih.1, ?_⟩
    change gain B (power (gain B) j x) (j+1) = response P Q (power (response P Q) j (x 0))
    rw [gain_head h hp ih.1, ih.2]

theorem power_below (h : Jet B P Q) (hx : Below x d) (k : Nat) :
    Below (power B k x) d ∧ power B k x d = power P k (x d) := by
  induction k with
  | zero => exact ⟨hx, rfl⟩
  | succ k ih =>
    exact ⟨h.lower _ _ ih.1, (h.head _ _ ih.1).trans (congrArg P ih.2)⟩

theorem power_sub (h : Jet B P Q) (k : Nat) (x y : Series α) :
    power B k (x - y) = power B k x - power B k y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change B (power B k (x - y)) = B (power B k x) - B (power B k y)
    rw [ih, h.sub]

theorem difference_power (h : Jet B P Q) (observe : Series α → Int)
    (hs : ∀ x y, observe (x - y) = observe x - observe y)
    (x : Series α) (j k : Nat) :
    difference (fun n => observe (power B n x)) j (k + j) =
      observe (power B k (power (gain B) j x)) := by
  induction j generalizing k with
  | zero => rfl
  | succ j ih =>
    rw [difference, show k+(j+1)+1 = (k+2)+j by omega, show k+(j+1) = (k+1)+j by omega,
      ih (k+2), ih (k+1), ← hs, ← power_next B (k+1), ← power_next B k,
      ← power_next B k, ← power_sub h]
    rfl

theorem power_idempotent (hp : ∀ x, P (P x) = P x) (k : Nat) (x : State α) :
    power P (k+1) x = P x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change P (power P (k+1) x) = P x
    rw [ih, hp]

theorem response_project (h : Jet B P Q) (hp : ∀ x, P (P x) = P x) (x : State α) :
    P (response P Q x) = P (Q (P x)) := by
  unfold response
  rw [h.pSub, h.pAdd, hp]
  funext s
  change P (Q x) s + P (Q (P x)) s - P (Q x) s = P (Q (P x)) s
  omega

theorem response_power_project (h : Jet B P Q) (hp : ∀ x, P (P x) = P x)
    (j : Nat) (x : State α) :
    P (power (response P Q) j x) = power (fun y => P (Q y)) j (P x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change P (response P Q (power (response P Q) j x)) = P (Q (power (fun y => P (Q y)) j (P x)))
    rw [response_project h hp, ih]

/-- A vanishing and a leading-difference law for an idempotent constant transfer. -/
theorem fixed_degree (h : Jet B P Q) (hp : ∀ x, P (P x) = P x)
    (read : State α → Int) (hs : ∀ x y, read (x - y) = read x - read y)
    (x : Series α) (d k : Nat) (hk : d < k) :
    let a n := read (power B n x d)
    difference a (d+1) k = 0 ∧
      difference a d k = read (power (fun y => P (Q y)) d (P (x 0))) := by
  dsimp only
  have hz : read 0 = 0 := by
    have he := hs (0 : State α) 0
    have hzero : (0 : State α) - 0 = 0 := by funext s; exact Int.sub_self _
    rw [hzero, Int.sub_self] at he
    exact he
  have hsub : ∀ u v : Series α, read ((u-v) d) = read (u d) - read (v d) :=
    fun u v => hs (u d) (v d)
  constructor
  · rw [show k = (k-(d+1))+(d+1) by omega, difference_power h (fun y => read (y d)) hsub]
    rw [(power_below h (gain_power h hp x (d+1)).1 _).1 _ (by omega), hz]
  · rw [show k = (k-(d+1)+1)+d by omega, difference_power h (fun y => read (y d)) hsub]
    rw [(power_below h (gain_power h hp x d).1 _).2, power_idempotent hp,
      (gain_power h hp x d).2, response_power_project h hp]

end LeanProofs.Research.RobustWindowCapacity.Transfer
