import LeanProofs.Research.CyclicGauge.Audit

namespace LeanProofs.CyclicGauge

open Lean.Grind Std

/-- Each mode may depend on the entire displacement. Its rigidity depends on the loss at one cell. -/
structure ElasticModel (m : Nat) (α : Type u) (V : Type v) where
  modes : List α
  mode : α → V → Rat
  location : α → Fin (m+2)
  work : V → Rat
  intact : α → Rat
  degrade : α → Rat

variable {m : Nat} {α : Type u} {V : Type v}

namespace ElasticModel

variable (M : ElasticModel m α V)

def rigidity (x : Frame (m+2)) (i : α) : Rat :=
  M.intact i - M.degrade i * (cell (M.location i)).read x

def potentialScore (x : Frame (m+2)) (v : V) : Rat :=
  2 * M.work v - (M.modes.map fun i => M.rigidity x i * (M.mode i v)^2).sum

def Equilibrium (x : Frame (m+2)) (u : V) : Prop :=
  ∀ v, M.work v = (M.modes.map fun i => M.rigidity x i * M.mode i u * M.mode i v).sum

variable {M} {x : Frame (m+2)} {u : V}

theorem potentialScore_eq_work (hu : M.Equilibrium x u) :
    M.potentialScore x u = M.work u := by
  have h := hu u
  unfold potentialScore
  simp only [Semiring.pow_two, ← Rat.mul_assoc]
  grind

/-- The gap to the equilibrium score is a sum of squared modal differences. -/
theorem work_sub_potentialScore (hu : M.Equilibrium x u) (v : V) :
    M.work u - M.potentialScore x v =
      (M.modes.map fun i => M.rigidity x i * (M.mode i u - M.mode i v)^2).sum := by
  have expand (is : List α) :
      (is.map fun i => M.rigidity x i * M.mode i u * M.mode i u).sum -
        2 * (is.map fun i => M.rigidity x i * M.mode i u * M.mode i v).sum +
        (is.map fun i => M.rigidity x i * (M.mode i v)^2).sum =
        (is.map fun i => M.rigidity x i * (M.mode i u - M.mode i v)^2).sum := by
    induction is with
    | nil => simp <;> grind
    | cons i is ih =>
      simp only [List.map_cons, List.sum_cons, Semiring.pow_two] at ih ⊢
      grind
  have h := expand M.modes
  have hu' := hu u
  have hv' := hu v
  unfold potentialScore
  grind

theorem potentialScore_le_work (hu : M.Equilibrium x u)
    (hk : ∀ i ∈ M.modes, 0 ≤ M.rigidity x i) (v : V) :
    M.potentialScore x v ≤ M.work u := by
  have nonneg (is : List α) (hs : ∀ i ∈ is, 0 ≤ M.rigidity x i) :
      0 ≤ (is.map fun i => M.rigidity x i * (M.mode i u - M.mode i v)^2).sum := by
    induction is with
    | nil => simp
    | cons i is ih =>
      have hi := Rat.mul_nonneg (hs i (by simp))
        (OrderedRing.sq_nonneg (a := M.mode i u - M.mode i v))
      have htail := ih (fun j hj => hs j (by simp [hj]))
      simp only [List.map_cons, List.sum_cons]
      grind
  have h := nonneg M.modes hk
  rw [← work_sub_potentialScore hu v] at h
  grind

variable (M)

/-- For a fixed displacement, the potential score is affine along every frame chord. -/
theorem potentialScore_chord (v : V) (x d : Frame (m+2)) (l r : Rat) :
    (l+r) * M.potentialScore x v =
      r * M.potentialScore (x.move d.neg l) v + l * M.potentialScore (x.move d r) v := by
  have sum_chord (is : List α) :
      (l+r) * (is.map fun i => M.rigidity x i * (M.mode i v)^2).sum =
        r * (is.map fun i => M.rigidity (x.move d.neg l) i * (M.mode i v)^2).sum +
        l * (is.map fun i => M.rigidity (x.move d r) i * (M.mode i v)^2).sum := by
    induction is with
    | nil => simp [Rat.mul_zero, Rat.add_zero]
    | cons i is ih =>
      have hterm :
          (l+r) * (M.rigidity x i * (M.mode i v)^2) =
            r * (M.rigidity (x.move d.neg l) i * (M.mode i v)^2) +
            l * (M.rigidity (x.move d r) i * (M.mode i v)^2) := by
        simp only [rigidity, Gauge.read_move, Gauge.read_neg]
        grind
      simp only [List.map_cons, List.sum_cons]
      grind
  have h := sum_chord M.modes
  unfold potentialScore
  grind

/-- The fixed-displacement score has no interior peak for any anchor and gauge family. -/
theorem potentialScore_noPeak (v : V) {a : Fin (m+2)} {s : List (Gauge (m+2))} :
    NoPeak a s (fun x => M.potentialScore x v) := by
  intro x d l r hl hr _ _
  have h := M.potentialScore_chord v x d l r
  by_cases hleft : M.potentialScore x v ≤ M.potentialScore (x.move d.neg l) v
  · exact Or.inl hleft
  · refine Or.inr ?_
    apply Classical.byContradiction
    intro hright
    have h₁ := Rat.mul_lt_mul_of_pos_left
      (show M.potentialScore (x.move d.neg l) v < M.potentialScore x v by grind) hr
    have h₂ := Rat.mul_lt_mul_of_pos_left
      (show M.potentialScore (x.move d r) v < M.potentialScore x v by grind) hl
    grind

theorem potentialScore_grid_iff (gauges : List (Gauge (m+2))) (limit : Rat) (v : V) :
    (∀ x, exposed gauges x → M.potentialScore x v ≤ limit) ↔
    (∀ y, AuditGrid gauges y → M.potentialScore y v ≤ limit) :=
  grid_iff gauges _ limit (M.potentialScore_noPeak v)

theorem potentialScore_audit_iff (gauges : List (Gauge (m+2))) (limit : Rat) :
    (∀ x, exposed gauges x → ∀ v, M.potentialScore x v ≤ limit) ↔
    (∀ y, AuditGrid gauges y → ∀ v, M.potentialScore y v ≤ limit) := by
  constructor
  · exact fun h y hy => h y hy.1
  · intro h x hx v
    exact (M.potentialScore_grid_iff gauges limit v).mpr (fun y hy => h y hy v) x hx

/-- Nonnegative rigidity at losses zero and one suffices on every exposed frame. -/
theorem rigidity_nonneg_of_endpoints {gauges : List (Gauge (m+2))} {x : Frame (m+2)}
    (hx : exposed gauges x) (i : α) (hi : 0 ≤ M.intact i) (hd : M.degrade i ≤ M.intact i) :
    0 ≤ M.rigidity x i := by
  obtain ⟨hl, hr⟩ := box_read hx (M.location i)
  have h₁ := Rat.mul_le_mul_of_nonneg_right hd hl
  have h₂ := Rat.mul_le_mul_of_nonneg_left hr hi
  unfold rigidity
  grind

end ElasticModel

/-- A bound on every trial score is equivalent to an equilibrium work bound on each grid frame. -/
theorem coupled_audit_iff (M : ElasticModel m α V) (gauges : List (Gauge (m+2))) (limit : Rat)
    (heq : ∀ y, AuditGrid gauges y → ∃ u, M.Equilibrium y u)
    (hk : ∀ y, AuditGrid gauges y → ∀ i ∈ M.modes, 0 ≤ M.rigidity y i) :
    (∀ x, exposed gauges x → ∀ v, M.potentialScore x v ≤ limit) ↔
    (∀ y, AuditGrid gauges y → ∃ u, M.Equilibrium y u ∧ M.work u ≤ limit) := by
  constructor
  · intro h y hy
    obtain ⟨u, hu⟩ := heq y hy
    exact ⟨u, hu, ElasticModel.potentialScore_eq_work hu ▸ h y hy.1 u⟩
  · intro h
    apply (M.potentialScore_audit_iff gauges limit).mpr
    intro y hy v
    obtain ⟨u, hu, hwork⟩ := h y hy
    exact Rat.le_trans (ElasticModel.potentialScore_le_work hu (hk y hy) v) hwork

/-- If equilibrium exists throughout the exposed set, grid checks bound every equilibrium work. -/
theorem equilibrium_work_audit_iff (M : ElasticModel m α V) (gauges : List (Gauge (m+2)))
    (limit : Rat) (heq : ∀ x, exposed gauges x → ∃ u, M.Equilibrium x u)
    (hk : ∀ y, AuditGrid gauges y → ∀ i ∈ M.modes, 0 ≤ M.rigidity y i) :
    (∀ x, exposed gauges x → ∀ u, M.Equilibrium x u → M.work u ≤ limit) ↔
    (∀ y, AuditGrid gauges y → ∃ u, M.Equilibrium y u ∧ M.work u ≤ limit) := by
  constructor
  · intro h y hy
    obtain ⟨u, hu⟩ := heq y hy.1
    exact ⟨u, hu, h y hy.1 u hu⟩
  · intro h x hx u hu
    have hscore := (coupled_audit_iff M gauges limit (fun y hy => heq y hy.1) hk).mpr h
    exact ElasticModel.potentialScore_eq_work hu ▸ hscore x hx u

end LeanProofs.CyclicGauge
