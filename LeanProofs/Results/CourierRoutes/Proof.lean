import Lean

namespace LeanProofs.Results.CourierRoutes

def Reachable (x y : Nat) : Prop :=
  ∃ a b c : Nat, x = 2*a + b + 3*c ∧ y = a + 2*b

theorem reachable_iff (x y : Nat) :
    Reachable x y ↔ (x+y)%3 = 0 ∧ x ≥ 2*(y%2)+y/2 := by
  constructor
  · rintro ⟨a,b,c,rfl,rfl⟩
    constructor <;> omega
  · rintro ⟨hmod,hmin⟩
    refine ⟨y%2,y/2,(x-(2*(y%2)+y/2))/3,?_,?_⟩ <;> omega

example : Reachable 4 2 := by
  exact ⟨0, 1, 1, by decide, by decide⟩

end LeanProofs.Results.CourierRoutes
