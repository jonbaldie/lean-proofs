import Std

namespace DirectedCompletion

abbrev Rel (V : Type) := V → V → Prop

structure Simple (G : Rel V) : Prop where
  symm : ∀ {x y}, G x y → G y x
  loopless : ∀ x, ¬ G x x

structure Completion (G D : Rel V) (U : List V) : Prop where
  loopless : ∀ x ∈ U, ¬ D x x
  total : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → D x y ∨ D y x
  both : ∀ x ∈ U, ∀ y ∈ U, (D x y ∧ D y x) ↔ G x y

def Side (W S : List V) (p : V → Bool) (b : Bool) (x : V) : Prop :=
  x ∈ W ∧ x ∉ S ∧ p x = b

def Strong (k : Nat) (D : Rel V) (W : List V) : Prop :=
  k < W.length ∧ ∀ (S : List V), S.length < k → ∀ (p : V → Bool),
    (∃ x, Side W S p true x) → (∃ y, Side W S p false y) →
    ∃ x y, Side W S p true x ∧ Side W S p false y ∧ D x y

def Avoid (k : Nat) (D : Rel V) (U : List V) : Prop :=
  ∀ W : List V, W.Nodup → W ⊆ U → ¬ Strong k D W

def Feasible (k : Nat) (G : Rel V) (U : List V) : Prop :=
  ∃ D : Rel V, Completion G D U ∧ Avoid k D U

end DirectedCompletion
