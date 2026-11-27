import LeanProofs.Research.NetworkLeastAction.Proof

namespace LeanProofs.Research.ChipFiringStar

open LeanProofs.Research.NetworkLeastAction

abbrev Vertex (d : Nat) := Option (Fin d)

/-- Leaf `i` has one incoming arc from the hub and `period i` return arcs. -/
structure Star (d : Nat) where
  period : Fin d → Nat
  phase : Fin d → Nat
  positive : ∀ i, 0 < period i
  reduced : ∀ i, phase i < period i

namespace Star

variable {d : Nat} (A : Star d)

def effect : Vertex d → Vertex d → Int
  | none, none => -(d : Int)
  | none, some _ => 1
  | some i, none => A.period i
  | some i, some j => if i = j then -(A.period i : Int) else 0

def active : Vertex d → Int → Prop
  | none, x => (d : Int) ≤ x
  | some i, x => (A.period i : Int) ≤ x

theorem off (v u : Vertex d) (hne : v ≠ u) : 0 ≤ A.effect v u := by
  cases v <;> cases u <;> simp_all [effect]

theorem mono (v : Vertex d) {x y : Int} (hle : x ≤ y) (hx : A.active v x) :
    A.active v y := by
  cases v <;> exact Int.le_trans hx hle

def initial (hub : Nat) : Stock (Vertex d)
  | none => hub
  | some i => A.phase i

theorem nonnegative_of_legal (s : Stock (Vertex d)) (w : List (Vertex d))
    (hs : ∀ u, 0 ≤ s u) (hw : Legal A.effect A.active s w) :
    ∀ u, 0 ≤ run A.effect s w u := by
  induction w generalizing s with
  | nil => exact hs
  | cons v w ih =>
    apply ih _ _ hw.2
    intro u
    by_cases hv : v = u
    · subst u
      have eligible := hw.1
      cases v <;> simp [active, fire, effect] at eligible ⊢ <;> omega
    · exact Int.add_nonneg (hs u) (A.off v u hv)

def residue (t : Nat) (i : Fin d) : Nat := (A.phase i + t) % A.period i

theorem residue_lt (t : Nat) (i : Fin d) : A.residue t i < A.period i :=
  Nat.mod_lt _ (A.positive i)

def profile (t : Nat) : Nat := ((List.finRange d).map (A.residue t)).sum

/-- The lcm of all return multiplicities, with empty lcm one. -/
def jointPeriod : Nat := (List.finRange d).foldr (fun i n => (A.period i).lcm n) 1

theorem jointPeriod_pos : 0 < A.jointPeriod := by
  unfold jointPeriod
  induction List.finRange d with
  | nil => exact Nat.zero_lt_one
  | cons i l ih => exact Nat.lcm_pos (A.positive i) ih

theorem period_dvd_jointPeriod (i : Fin d) : A.period i ∣ A.jointPeriod := by
  have aux (l : List (Fin d)) (hi : i ∈ l) :
      A.period i ∣ l.foldr (fun j n => (A.period j).lcm n) 1 := by
    induction l with
    | nil => simp at hi
    | cons j l ih =>
      rcases List.mem_cons.mp hi with rfl | ht
      · exact Nat.dvd_lcm_left _ _
      · exact Nat.dvd_trans (ih ht) (Nat.dvd_lcm_right _ _)
  exact aux _ (List.mem_finRange i)

theorem profile_mod_jointPeriod (t : Nat) : A.profile (t % A.jointPeriod) = A.profile t := by
  unfold profile
  congr 1
  apply List.map_congr_left
  intro i _
  unfold residue
  rw [← Nat.add_mod_mod, Nat.mod_mod_of_dvd _ (A.period_dvd_jointPeriod i), Nat.add_mod_mod]

theorem exists_hit_iff_within_period (K : Nat) :
    (∃ t, K ≤ A.profile t) ↔ ∃ t < A.jointPeriod, K ≤ A.profile t := by
  constructor
  · rintro ⟨t, h⟩
    exact ⟨t % A.jointPeriod, Nat.mod_lt _ A.jointPeriod_pos, (A.profile_mod_jointPeriod t).symm ▸ h⟩
  · rintro ⟨t, _, h⟩
    exact ⟨t, h⟩

/-- The candidate stock after `t` hub firings and a full leaf drain.
Reachability also requires the hub guard at every earlier round. -/
def drained (total : Int) (t : Nat) : Stock (Vertex d)
  | none => total - (A.profile t : Int)
  | some i => A.residue t i

theorem initial_eq_drained (hub : Nat) :
    A.initial hub = A.drained ((hub : Int) + (A.profile 0 : Int)) 0 := by
  funext v
  cases v with
  | none => simp [initial, drained]
  | some i => simp [initial, drained, residue, Nat.mod_eq_of_lt (A.reduced i)]

theorem hub_guard (K t : Nat) :
    A.active none (A.drained ((d : Int) + (K : Int) - 1) t none) ↔ A.profile t < K := by
  simp only [active, drained]
  omega

theorem drained_stable (K t : Nat) :
    Stable A.active (A.drained ((d : Int) + (K : Int) - 1) t) ↔ K ≤ A.profile t := by
  constructor
  · intro h
    have hn := h none
    rw [A.hub_guard] at hn
    omega
  · intro h v
    cases v with
    | none => rw [A.hub_guard]; omega
    | some i =>
      have := A.residue_lt t i
      simp only [active, drained]
      omega

def totalStock (s : Stock (Vertex d)) : Int :=
  s none + ((List.finRange d).map (fun i => s (some i))).sum

private theorem sum_add {α : Type} (l : List α) (f g : α → Int) :
    (l.map (fun i => f i + g i)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_single (i : Fin d) (a : Int) (l : List (Fin d)) (hl : l.Nodup) :
    (l.map (fun j => if i = j then a else 0)).sum = if i ∈ l then a else 0 := by
  induction l with
  | nil => simp
  | cons j l ih =>
    have ⟨hj, ht⟩ := List.nodup_cons.mp hl
    by_cases h : i = j
    · subst j
      simp [ih ht, hj]
    · simp [h, ih ht]

theorem totalStock_fire (s : Stock (Vertex d)) (v : Vertex d) :
    totalStock (fire A.effect s v) = totalStock s := by
  unfold totalStock
  simp only [fire, sum_add]
  cases v with
  | none =>
    have h : ((List.finRange d).map (fun _ => (1 : Int))).sum = d := by
      change ((List.finRange d).map (Function.const (Fin d) (1 : Int))).sum = d
      rw [List.map_const, List.sum_replicate_int, List.length_finRange]
      simp
    simp only [effect, h]
    omega
  | some i =>
    simp only [effect, sum_single i _ _ (List.nodup_finRange d), List.mem_finRange, ite_true]
    omega

theorem totalStock_run (s : Stock (Vertex d)) (w : List (Vertex d)) :
    totalStock (run A.effect s w) = totalStock s := by
  induction w generalizing s with
  | nil => rfl
  | cons v w ih => exact (ih _).trans (A.totalStock_fire s v)

private theorem sum_natCast {α : Type} (l : List α) (f : α → Nat) :
    (l.map (fun i => (f i : Int))).sum = ((l.map f).sum : Int) := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem totalStock_drained (total : Int) (t : Nat) :
    totalStock (A.drained total t) = total := by
  simp [totalStock, drained, sum_natCast, profile]

theorem run_eq_drained (total : Int) (t u : Nat) (w : List (Vertex d))
    (hleaves : ∀ i, run A.effect (A.drained total t) w (some i) = (A.residue u i : Int)) :
    run A.effect (A.drained total t) w = A.drained total u := by
  funext v
  cases v with
  | some i => exact hleaves i
  | none =>
    have h := (A.totalStock_run (A.drained total t) w).trans (A.totalStock_drained total t)
    simp only [totalStock, hleaves, sum_natCast] at h
    change _ = total - (((List.finRange d).map (A.residue u)).sum : Int)
    omega

end Star

end LeanProofs.Research.ChipFiringStar
