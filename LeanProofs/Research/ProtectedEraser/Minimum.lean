import LeanProofs.Research.UniversalEraser.Gap
import LeanProofs.Research.UniversalEraser.Hard

namespace LeanProofs.Research.ProtectedEraser

open LeanProofs.Results.EraserFork
open LeanProofs.Research.UniversalEraser (GapRun steps_iff_gapRun steps_reverse protected_reverse)

structure Fork (source target : Word) : Prop where
  adj : AdjFrom none source
  keep : Steps source target
  erase : Steps source []

def Fits (target : Word) (budget : Nat) : Prop :=
  ∃ source : Word, source.length ≤ budget ∧ Fork source target

def Optimal (target : Word) (cost : Nat) : Prop :=
  Fits target cost ∧ ∀ source : Word, Fork source target → cost ≤ source.length

theorem Optimal.budget_iff {target : Word} {cost : Nat} (h : Optimal target cost) (b : Nat) :
    Fits target b ↔ cost ≤ b := by
  constructor
  · rintro ⟨s, hs, hf⟩
    exact Nat.le_trans (h.2 s hf) hs
  · intro hb
    obtain ⟨s, hs, hf⟩ := h.1
    exact ⟨s, Nat.le_trans hs hb, hf⟩

theorem Fits.mono {target : Word} {m n : Nat} (h : Fits target m) (mn : m ≤ n) : Fits target n := by
  obtain ⟨s, hs, hf⟩ := h
  exact ⟨s, Nat.le_trans hs mn, hf⟩

theorem Fork.reverse {s t : Word} (h : Fork s t) : Fork s.reverse t.reverse :=
  ⟨protected_reverse h.adj, steps_reverse h.keep, by simpa using steps_reverse h.erase⟩

theorem adj_weak {p : Option Letter} {w : Word} (h : AdjFrom p w) : AdjFrom none w := by
  cases w with
  | nil => trivial
  | cons x xs => exact ⟨Or.inl rfl, h.2⟩

private theorem adj_prefix {p : Option Letter} (u v : Word)
    (h : AdjFrom p (u ++ v)) : AdjFrom p u := by
  induction u generalizing p with
  | nil => trivial
  | cons x xs ih => exact ⟨h.1, ih h.2⟩

theorem adj_join {p : Option Letter} {u v : Word} (hu : AdjFrom p u)
    (hv : AdjFrom (u.getLast?.or p) v) : AdjFrom p (u ++ v) := by
  induction u generalizing p with
  | nil => exact hv
  | cons x xs ih =>
    refine ⟨hu.1, ih hu.2 ?_⟩
    cases xs with
    | nil => exact hv
    | cons y ys =>
      cases h : (y :: ys).getLast? with
      | none => simp at h
      | some z => simpa only [List.getLast?_cons, h, Option.getD_some, Option.or] using hv

theorem Fork.join {s u t v : Word} (hs : Fork s t) (hu : Fork u v)
    (boundary : AdjFrom s.getLast? u) : Fork (s ++ u) (t ++ v) where
  adj := adj_join hs.adj (by simpa using boundary)
  keep := by simpa using (hs.keep.context [] u).trans (by simpa using hu.keep.context t [])
  erase := by simpa using (hs.erase.context [] u).trans hu.erase

def repeatsAfter (prev : Letter) : Word → Nat
  | [] => 0
  | x :: xs => (if prev = x then 1 else 0) + repeatsAfter x xs

def repeats : Word → Nat
  | [] => 0
  | x :: xs => repeatsAfter x xs

private theorem gap_charge {x y : Letter} {g rest : Word}
    (adj : AdjFrom (some x) (g ++ y :: rest)) (erase : Steps g []) :
    3 * (if x = y then 1 else 0) ≤ g.length := by
  split
  · next eq =>
    subst y
    cases erase with
    | refl => simp [AdjFrom] at adj
    | tail step _ =>
      have := protected_step_length (adj_weak (adj_prefix g _ adj)) step
      omega
  · simp

private theorem gap_length_after {x : Letter} {s t : Word} (run : GapRun s t)
    (adj : AdjFrom (some x) s) : t.length + 3 * repeatsAfter x t ≤ s.length := by
  induction run generalizing x with
  | nil _ => simp [repeatsAfter]
  | @cons g rest tail y erase _ ih =>
    obtain ⟨_, h⟩ := adj_suffix g (y :: rest) (some x) adj
    have a := ih h.2
    have b := gap_charge adj erase
    simp only [List.length_append, List.length_cons, repeatsAfter]
    omega

theorem run_lower_bound {source target : Word} (adj : AdjFrom none source)
    (keep : Steps source target) : target.length + 3 * repeats target ≤ source.length := by
  cases steps_iff_gapRun.mp keep with
  | nil _ => simp [repeats]
  | @cons g rest tail x _ h =>
    obtain ⟨_, a⟩ := adj_suffix g (x :: rest) none adj
    have := gap_length_after h a.2
    simp only [List.length_append, List.length_cons, repeats]
    omega

theorem protected_erase_small {s : Word} (adj : AdjFrom none s) (erase : Steps s []) :
    s.length ≠ 1 ∧ s.length ≠ 2 ∧ s.length ≠ 4 := by
  cases erase with
  | refl => decide
  | tail step rest =>
    have h := protected_step_length adj step
    refine ⟨by omega, by omega, ?_⟩
    intro h4
    have small := small_steps_length rest (by omega)
    simp only [List.length_nil] at small
    omega

def Constant (t : Word) : Prop := ∃ x : Letter, ∀ y ∈ t, y = x

theorem constant_iff_replicate {t : Word} : Constant t ↔ ∃ x, t = List.replicate t.length x := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    induction t with
    | nil => rfl
    | cons y ys ih =>
      rw [List.length_cons, List.replicate_succ, hx y (by simp)]
      exact congrArg (x :: ·) (ih (fun z hz => hx z (List.mem_cons_of_mem _ hz)))
  · rintro ⟨x, hx⟩
    refine ⟨x, fun y hy => ?_⟩
    rw [hx] at hy
    exact List.eq_of_mem_replicate hy

end LeanProofs.Research.ProtectedEraser
