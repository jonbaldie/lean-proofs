import LeanProofs.Research.DirectedCompletion.Basic

namespace DirectedCompletion

inductive GadgetKind where
  | acyclic
  | extreme
  deriving DecidableEq

def GadgetOK (g : GadgetKind) (ab ac bc : Prop) : Prop :=
  match g with
  | .acyclic => ¬ (ab ∧ bc ∧ ¬ ac) ∧ ¬ (¬ ab ∧ ¬ bc ∧ ac)
  | .extreme => (ab ↔ ac)

instance (g : GadgetKind) (ab ac bc : Prop) [Decidable ab] [Decidable ac] [Decidable bc] :
    Decidable (GadgetOK g ab ac bc) := by
  cases g <;> unfold GadgetOK <;> infer_instance

private def attaches (g : GadgetKind) (i : Fin 7) : Prop :=
  match g with
  | .acyclic => i = 0
  | .extreme => i = 1 ∨ i = 2

private instance (g : GadgetKind) (i : Fin 7) : Decidable (attaches g i) := by
  cases g <;> unfold attaches <;> infer_instance

def gadgetEdge (g : GadgetKind) (i j : Fin 7) : Prop :=
  (i.val < 4 ∧ 4 ≤ j.val) ∨ (j.val < 4 ∧ 4 ≤ i.val) ∨
  (i = 3 ∧ attaches g j) ∨ (j = 3 ∧ attaches g i)

instance (g : GadgetKind) (i j : Fin 7) : Decidable (gadgetEdge g i j) := by
  unfold gadgetEdge
  infer_instance

theorem gadgetSimple (g : GadgetKind) : Simple (gadgetEdge g) := by
  constructor
  · intro x y
    unfold gadgetEdge
    grind only
  · cases g <;> decide

theorem gadget_terminals {g : GadgetKind} {i j : Fin 7}
    (hi : i.val < 3) (hj : j.val < 3) : ¬ gadgetEdge g i j := by
  have h : ∀ g : GadgetKind, ∀ i j : Fin 7, i.val < 3 → j.val < 3 → ¬ gadgetEdge g i j := by
    intro g
    cases g <;> decide
  exact h g i j hi hj

end DirectedCompletion
