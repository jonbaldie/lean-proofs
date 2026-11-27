import LeanProofs.Research.ProtectedEraser.Proof

namespace LeanProofs.Research.UniversalEraser

open LeanProofs.Results.EraserFork LeanProofs.Research.ProtectedEraser

def Covers (source : Word) (n : Nat) : Prop :=
  ∀ target : Word, target.length ≤ n → Steps source target

def Host (source : Word) (n : Nat) : Prop := AdjFrom none source ∧ Covers source n

theorem covers_append {p q : Word} {n m : Nat} (hp : Covers p n) (hq : Covers q m) :
    Covers (p ++ q) (n + m) := by
  intro w hw
  have ha : (w.take n).length ≤ n := List.length_take_le ..
  have hb : (w.drop n).length ≤ m := by simp only [List.length_drop]; omega
  have a := Steps.context [] q (hp _ ha)
  have b := Steps.context (w.take n) [] (hq _ hb)
  have c : Steps (p ++ q) (w.take n ++ w.drop n) :=
    (by simpa only [List.nil_append] using a : Steps (p ++ q) (w.take n ++ q)).trans
      (by simpa only [List.append_nil] using b)
  simpa only [List.take_append_drop] using c

private theorem map_step {s t : Word} (f : Letter → Letter)
    (hf : ∀ x y, f x = f y → x = y) (h : Step s t) : Step (s.map f) (t.map f) := by
  cases h with
  | pair p q x => simpa using Step.pair (p.map f) (q.map f) (f x)
  | sandwich p q x y h =>
    simpa using Step.sandwich (p.map f) (q.map f) (f x) (f y) (fun hn => h (hf x y hn))

private theorem map_steps {s t : Word} (f : Letter → Letter)
    (hf : ∀ x y, f x = f y → x = y) (h : Steps s t) : Steps (s.map f) (t.map f) := by
  induction h with
  | refl => exact .refl _
  | tail h _ ih => exact .tail (map_step f hf h) ih

private theorem map_adj (f : Letter → Letter) (hf : ∀ x y, f x = f y → x = y)
    (s : Word) (p : Option Letter) : AdjFrom p s → AdjFrom (p.map f) (s.map f) := by
  induction s generalizing p with
  | nil => simp [AdjFrom]
  | cons x s ih =>
    intro h
    refine ⟨?_, ih _ h.2⟩
    cases p with
    | none => exact Or.inl rfl
    | some y =>
      apply Or.inr
      intro hn
      have eq : f y = f x := Option.some.inj hn
      have orig : (some y : Option Letter) = some x := congrArg some (hf y x eq)
      exact h.1.elim (by simp) (fun ne => ne orig)

private theorem append_adj (p q : Word) (prev : Option Letter)
    (hp : AdjFrom prev p) (hq : AdjFrom (p.getLast?.or prev) q) : AdjFrom prev (p ++ q) := by
  induction p generalizing prev with
  | nil => simpa using hq
  | cons x p ih =>
    refine ⟨hp.1, ih _ hp.2 ?_⟩
    cases p with
    | nil => simpa using hq
    | cons y ys =>
      rw [List.getLast?_cons_cons, List.getLast?_cons] at hq
      rw [List.getLast?_cons]
      exact hq

private theorem other_inv (x : Letter) : other (other (other x)) = x := by cases x <;> rfl

private theorem other_injective (x y : Letter) (h : other x = other y) : x = y := by
  simpa only [other_inv] using congrArg (fun z => other (other z)) h

private theorem recolor_adj {q : Word} (h : AdjFrom none q) (p : Option Letter) :
    AdjFrom p q ∨ AdjFrom p (q.map other) := by
  cases p with
  | none => exact Or.inl h
  | some y =>
    cases q with
    | nil => exact Or.inl trivial
    | cons x q =>
      by_cases eq : y = x
      · subst y
        have ht := map_adj other other_injective q (some x) h.2
        exact Or.inr ⟨Or.inr (fun hn => other_ne x (Option.some.inj hn).symm), ht⟩
      · exact Or.inl ⟨Or.inr (fun hn => eq (Option.some.inj hn)), h.2⟩

private theorem recolor_covers {q : Word} {m : Nat} (h : Covers q m) :
    Covers (q.map other) m := by
  intro w hw
  have reach := h (w.map (fun x => other (other x))) (by simpa using hw)
  have mapped := map_steps other other_injective reach
  simpa [List.map_map, Function.comp_def, other_inv] using mapped

theorem host_append {p q : Word} {n m : Nat} (hp : Host p n) (hq : Host q m) :
    ∃ w, Host w (n + m) ∧ w.length = p.length + q.length := by
  rcases recolor_adj hq.1 p.getLast? with h | h
  · exact ⟨p ++ q, ⟨append_adj p q none hp.1 (by simpa using h), covers_append hp.2 hq.2⟩, by simp⟩
  · exact ⟨p ++ q.map other,
      ⟨append_adj p _ none hp.1 (by simpa using h), covers_append hp.2 (recolor_covers hq.2)⟩, by simp⟩

theorem host_repeat {source : Word} {n : Nat} (h : Host source n) (k : Nat) :
    ∃ w, Host w (k * n) ∧ w.length = k * source.length := by
  induction k with
  | zero =>
    refine ⟨[], ⟨trivial, ?_⟩, by simp⟩
    intro w hw
    have hz : w = [] := by simpa using hw
    subst w
    exact .refl _
  | succ k ih =>
    obtain ⟨w, hw, hlen⟩ := ih
    obtain ⟨z, hz, hlen'⟩ := host_append hw h
    exact ⟨z, by simpa only [Nat.succ_mul] using hz, by rw [hlen', hlen, Nat.succ_mul]⟩

end LeanProofs.Research.UniversalEraser
