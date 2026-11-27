import LeanProofs.Research.UniversalEraser.Hard

namespace LeanProofs.Research.UniversalEraser

open LeanProofs.Research.ProtectedEraser LeanProofs.Results.EraserFork

theorem letter_surjective_of_injective {f : Letter → Letter} (inj : Function.Injective f) :
    Function.Surjective f := by
  have ab : f .a ≠ f .b := fun e => Letter.noConfusion (inj e)
  have ac : f .a ≠ f .c := fun e => Letter.noConfusion (inj e)
  have bc : f .b ≠ f .c := fun e => Letter.noConfusion (inj e)
  intro x
  cases ha : f .a <;> cases hb : f .b <;> cases hc : f .c <;> cases x <;>
    first | exact ⟨.a,ha⟩ | exact ⟨.b,hb⟩ | exact ⟨.c,hc⟩ | simp_all

private theorem topCovers_map {s : Word} {n : Nat} (f g : Letter → Letter)
    (inj : Function.Injective f) (fg : ∀ x, f (g x) = x) (h : TopCovers s n) :
    TopCovers (s.map f) n := by
  intro t ht
  have hit := map_steps f (fun _ _ e => inj e) (h (t.map g) (by simpa using ht))
  simpa [List.map_map,Function.comp_def,fg] using hit

theorem topCovers_map_iff {s : Word} {n : Nat} (f : Letter → Letter)
    (inj : Function.Injective f) (surj : Function.Surjective f) :
    TopCovers (s.map f) n ↔ TopCovers s n := by
  let g := fun x => (surj x).choose
  have fg (x : Letter) : f (g x) = x := (surj x).choose_spec
  have gf (x : Letter) : g (f x) = x := inj (fg _)
  refine ⟨fun h => ?_, topCovers_map f g inj fg⟩
  have gi : Function.Injective g := fun {_ _} e => by simpa [fg] using congrArg f e
  simpa [List.map_map,Function.comp_def,gf] using topCovers_map g f gi gf h

theorem host_map_iff {s : Word} {n : Nat} (f : Letter → Letter)
    (inj : Function.Injective f) (surj : Function.Surjective f) :
    Host (s.map f) n ↔ Host s n := by
  have transport (s : Word) (g : Letter → Letter) (gi : Function.Injective g)
      (gs : Function.Surjective g) (h : Host s n) : Host (s.map g) n := by
    refine ⟨map_adj g (fun _ _ e => gi e) _ none h.1, ?_⟩
    intro t ht
    have top : TopCovers s t.length := fun v hv => h.2 v (hv ▸ ht)
    exact (topCovers_map_iff _ gi gs).mpr top t rfl
  refine ⟨fun h => ?_, transport _ _ inj surj⟩
  let g := fun x => (surj x).choose
  have fg (x : Letter) : f (g x) = x := (surj x).choose_spec
  have gf (x : Letter) : g (f x) = x := inj (fg _)
  have gi : Function.Injective g := fun {_ _} e => by simpa [fg] using congrArg f e
  have gs : Function.Surjective g := fun x => ⟨f x, gf x⟩
  simpa [List.map_map,Function.comp_def,gf] using transport _ g gi gs h

end LeanProofs.Research.UniversalEraser
