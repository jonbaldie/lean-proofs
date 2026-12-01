import LeanProofs.Research.GaugePhase.Graph
import LeanProofs.Research.LaminatedGauge.Vertex

namespace LeanProofs.GaugePhase

open Lean.Grind Std
open OrderedRing Field.IsOrdered
open LeanProofs.LaminatedGauge

def lower (i : Cells n) : Reading (Cells n) where
  read x := -x i
  cap := 0
  affine := by intros; simp [move, Rat.neg_add, Rat.mul_neg]

def upper (i : Cells n) : Reading (Cells n) where
  read x := x i
  cap := 1
  affine := by intros; rfl

def edge (i j : Cells n) : Reading (Cells n) where
  read x := x i + x j
  cap := 1
  affine := by intros; simp [move, Rat.mul_add]; grind

def rows (G : Graph n) : List (Reading (Cells n)) :=
  (List.finRange n).map lower ++ (List.finRange n).map upper ++
    (List.finRange n).flatMap (fun i =>
      ((List.finRange n).filter (fun j => G.adj i j)).map (edge i))

theorem lower_mem (G : Graph n) (i : Cells n) : lower i ∈ rows G := by
  simp [rows]

theorem upper_mem (G : Graph n) (i : Cells n) : upper i ∈ rows G := by
  simp [rows]

theorem edge_mem (G : Graph n) (i j : Cells n) (h : G.adj i j = true) :
    edge i j ∈ rows G := by
  simp only [rows, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_filter, List.mem_finRange, true_and]
  exact Or.inr ⟨i, j, h, rfl⟩

theorem feasible_iff (G : Graph n) (x : Loss n) :
    LaminatedGauge.Feasible (rows G) x ↔ G.Feasible x := by
  constructor
  · intro h
    constructor
    · intro i
      have a := h (lower i) (lower_mem G i)
      have b := h (upper i) (upper_mem G i)
      simp [lower] at a
      simp [upper] at b
      exact ⟨by grind, b⟩
    · intro i j hij
      simpa [edge] using h (edge i j) (edge_mem G i j hij)
  · intro h r hr
    simp only [rows, List.mem_append, List.mem_map, List.mem_flatMap,
      List.mem_filter, List.mem_finRange, true_and] at hr
    rcases hr with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, j, hj, rfl⟩
    · simp only [lower]; have := (h.1 i).1; grind
    · exact h.1 i |>.2
    · exact h.2 i j hj

theorem trapped (G : Graph n) : Trapped (rows G) := by
  intro v h
  funext i
  have a := h (lower i) (lower_mem G i)
  have b := h (upper i) (upper_mem G i)
  simp only [lower] at a
  simp only [upper] at b
  grind

def HalfIntegral (x : Loss n) : Prop :=
  ∀ i, x i = 0 ∨ x i = (1 : Rat) / 2 ∨ x i = 1

def direction (x : Loss n) : Loss n := fun i =>
  if x i = 0 ∨ x i = 1 ∨ x i = (1 : Rat) / 2 then 0
  else if x i < (1 : Rat) / 2 then -1 else 1

theorem pinned_half_integral (G : Graph n) {x : Loss n}
    (hx : G.Feasible x) (hp : Pinned (rows G) x) : HalfIntegral x := by
  have hd : direction x = fun _ => 0 := by
    apply hp
    intro r hr ht
    simp only [rows, List.mem_append, List.mem_map, List.mem_flatMap,
      List.mem_filter, List.mem_finRange, true_and] at hr
    rcases hr with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, j, hij, rfl⟩
    · have hi : x i = 0 := by simp only [lower] at ht; grind
      simp [lower, direction, hi]
    · have hi : x i = 1 := by simpa [upper] using ht
      simp [upper, direction, hi]
    · simp only [edge] at ht ⊢
      have hi := hx.1 i
      have hj := hx.1 j
      simp only [direction]
      (try split) <;> (try split) <;> (try split) <;> (try split) <;> grind
  intro i
  have hi := congrFun hd i
  simp only [direction] at hi
  split at hi
  · rename_i h
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  · split at hi <;> grind

theorem affine_dominates_half (G : Graph n) (score : Loss n → Rat)
    (slope : Loss n → Rat)
    (affine : ∀ x v t, score (move x v t) = score x + t * slope v)
    {x : Loss n} (hx : G.Feasible x) :
    ∃ y : Loss n, G.Feasible y ∧ HalfIntegral y ∧ score x ≤ score y := by
  have noPeak : NoPeak (rows G) score := by
    intro x v l r hl hr _ _
    rw [affine, affine]
    have hrev : slope (reverse v) = -slope v := by
      have h := affine x v 0
      have h' := affine (move x v 1) (reverse v) 1
      have he : move (move x v 1) (reverse v) 1 = x := by
        funext i
        simp [move, reverse]
        grind
      rw [he, affine] at h'
      grind
    rw [hrev]
    by_cases h : 0 ≤ slope v
    · right
      have := mul_nonneg (show 0 ≤ r by grind) h
      grind
    · left
      have := mul_nonneg (show 0 ≤ l by grind) (show 0 ≤ -slope v by grind)
      grind
  obtain ⟨y, hy, hp, hs⟩ := pinned_dominates (trapped G) noPeak ((feasible_iff G x).2 hx)
  exact ⟨y, (feasible_iff G y).1 hy, pinned_half_integral G ((feasible_iff G y).1 hy) hp, hs⟩

end LeanProofs.GaugePhase
