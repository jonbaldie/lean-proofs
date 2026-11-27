import LeanProofs.Research.ExtremalConnectivity.Remainder

namespace ExtremalConnectivity.Cyclic

private abbrev residue {L : Nat} (x y : Fin L) := (x.val + y.val) % L

private abbrev reflectAt {L} (t x : Fin L) := rowEntry (Nat.le_refl L) x t

private theorem reflect_spec {L} (t x y : Fin L) :
    y = reflectAt t x ↔ residue x y = t.val := by
  rw [eq_comm, rowEntry_iff, eq_comm]

private theorem reflect_inj {L} (t : Fin L) {x y : Fin L}
    (eq : reflectAt t x = reflectAt t y) : x = y := by
  have h₁ := (reflect_spec t x _).mp rfl
  have h₂ := (reflect_spec t y _).mp rfl
  rw [← eq] at h₂
  simp only [residue, add_mod_fin] at h₁ h₂
  apply Fin.ext
  split at h₁ <;> split at h₂ <;> omega

private def next {L} (x : Fin L) : Fin L :=
  ⟨if x.val + 1 < L then x.val + 1 else 0, by split <;> omega⟩

private theorem next_residue {L} (x y : Fin L) :
    residue (next x) y ≤ residue x y + 1 := by
  unfold residue
  rw [add_mod_fin (next x) y, add_mod_fin x y]
  simp only [next]
  split <;> split <;> split <;> omega

private theorem closed_circle {L} {P : Fin L → Prop} (s : Fin L) (start : P s)
    (step : ∀ x, P x → P (next x)) : ∀ y, P y := by
  have hL := s.pos
  have forward (x : Fin L) (hx : P x) (t : Nat) :
      ∀ h : x.val + t < L, P ⟨x.val + t,h⟩ := by
    induction t with
    | zero => simpa using hx
    | succ t ih =>
      intro h
      have prev := step _ (ih (by omega))
      simpa [next, Nat.add_assoc, h] using prev
  have last : P ⟨L-1, by omega⟩ := by
    have h : s.val + (L-1-s.val) = L-1 := by omega
    simpa [h] using forward s start (L-1-s.val) (by omega)
  have zero : P ⟨0, by omega⟩ := by
    simpa [next, show ¬(L-1+1 < L) by omega] using step _ last
  intro y
  simpa using forward ⟨0,by omega⟩ zero y.val (by simp)

private theorem packing {L a} (h : a < L) {A B : List (Fin L)}
    (da : A.Nodup) (db : B.Nodup)
    (bound : ∀ x ∈ A, ∀ y ∈ B, residue x y < a) :
    A.length + B.length ≤ L := by
  let t : Fin L := ⟨L-1, by omega⟩
  have dis : (A ++ B.map (reflectAt t)).Nodup := by
    refine List.nodup_append.mpr ⟨da, List.Pairwise.map _ (fun _ _ ne eq => ne (reflect_inj t eq)) db, ?_⟩
    intro x hx z hz eq
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    have sum := (reflect_spec t y x).mp eq
    have hb := bound x hx y hy
    simp only [residue, Nat.add_comm y.val x.val, t] at sum hb
    omega
  have size := dis.length_le_of_subset (l₂ := List.finRange L) (fun x _ => List.mem_finRange x)
  simpa using size

private theorem interval_bound {L a} (h : a < L) {A B : List (Fin L)}
    (da : A.Nodup) (db : B.Nodup) (na : A ≠ []) (nb : B ≠ [])
    (bound : ∀ x ∈ A, ∀ y ∈ B, residue x y < a) :
    A.length + B.length ≤ a + 1 := by
  by_cases terminal : a + 1 = L
  · exact terminal ▸ packing h da db bound
  · obtain ⟨s, hs⟩ := A.exists_mem_of_ne_nil na
    obtain ⟨y, hy⟩ := B.exists_mem_of_ne_nil nb
    have boundary : ∃ x ∈ A, next x ∉ A := by
      apply Classical.byContradiction
      intro no
      have step (x) (hx : x ∈ A) : next x ∈ A :=
        Classical.byContradiction fun m => no ⟨x, hx, m⟩
      let t : Fin L := ⟨a,h⟩
      have atMirror := closed_circle s hs step (reflectAt t y)
      have atSum := (reflect_spec t y _).mp rfl
      have small := bound _ atMirror y hy
      simp only [residue, Nat.add_comm y.val _, t] at atSum small
      omega
    obtain ⟨x, hx, fresh⟩ := boundary
    have bigger := interval_bound (a := a+1) (by omega) (List.nodup_cons.mpr ⟨fresh, da⟩)
      db (List.cons_ne_nil (next x) A) nb (by
        intro u hu v hv
        rcases List.mem_cons.mp hu with rfl | hu
        · have := next_residue x v
          have := bound x hx v hv
          omega
        · exact Nat.lt_trans (bound u hu v hv) (by omega))
    simp only [List.length_cons] at bigger
    omega
termination_by L - a

theorem cut_bound {L a} (ha : a ≤ L) {A B : List (Fin L)}
    (da : A.Nodup) (db : B.Nodup) (na : A ≠ []) (nb : B ≠ [])
    (dis : ∀ x ∈ A, x ∉ B)
    (cut : ∀ x ∈ A, ∀ y ∈ B, ¬ (sumGraph L a).adj x y) :
    A.length + B.length ≤ min L (a + 1) := by
  have nodup := List.nodup_append.mpr ⟨da, db, fun x hx _ hy e => dis x hx (e ▸ hy)⟩
  have size := nodup.length_le_of_subset (l₂ := List.finRange L) (fun x _ => List.mem_finRange x)
  simp only [List.length_append, List.length_finRange] at size
  by_cases h : a < L
  · have bound := interval_bound h da db na nb (by
      intro x hx y hy
      have ne : x ≠ y := fun e => dis x hx (e ▸ hy)
      exact Nat.lt_of_not_ge fun ge => cut x hx y hy ⟨ne, ge⟩)
    omega
  · omega

theorem remainder_connected {L a} (pos : 0 < L) (ha : a ≤ L) :
    (sumGraph L a).KConnected L (L - 1 - a) := by
  refine ⟨by omega, ?_⟩
  intro A B da db na nb dis cut
  have := cut_bound ha da db na nb dis cut
  omega

theorem independent_bound {L a} (lo : 2 ≤ a) (hi : a ≤ L) {A : List (Fin L)}
    (ind : (sumGraph L a).Independent A) : A.length ≤ a := by
  apply Classical.byContradiction
  intro large
  have sat {x} (hx : x ∈ A) : intervalRow hi x ⊆ A.erase x := by
    have incl : A.erase x ⊆ intervalRow hi x := by
      intro z hz
      have ne : x ≠ z := fun e => ind.1.not_mem_erase (e ▸ hz)
      apply (mem_intervalRow hi x z).mpr
      exact Nat.lt_of_not_ge fun ge =>
        ind.2 x hx z (List.mem_of_mem_erase hz) ne ⟨ne, ge⟩
    intro y hy
    apply Classical.byContradiction
    intro missing
    have distinct := List.nodup_cons.mpr ⟨missing, ind.1.erase x⟩
    have sub : y :: A.erase x ⊆ intervalRow hi x := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | h
      · exact hy
      · exact incl h
    have size := distinct.length_le_of_subset sub
    simp only [List.length_cons, List.length_erase_of_mem hx, intervalRow_length] at size
    omega
  let zero : Fin L := ⟨0, by omega⟩
  let one : Fin L := ⟨1, by omega⟩
  have reflMem {x} (hx : x ∈ A) (t : Fin L) (ht : t.val < a) : reflectAt t x ∈ A.erase x := by
    apply sat hx
    apply (mem_intervalRow hi x _).mpr
    change residue x (reflectAt t x) < a
    rw [(reflect_spec t x _).mp rfl]
    exact ht
  have step (x) (hx : x ∈ A) : next x ∈ A := by
    have first := List.mem_of_mem_erase (reflMem hx zero (by dsimp [zero]; omega))
    have second := List.mem_of_mem_erase (reflMem first one (by dsimp [one]; omega))
    have eq : reflectAt one (reflectAt zero x) = next x := by
      apply Fin.ext
      simp only [reflectAt, rowEntry, zero, one, next]
      split <;> split <;> split <;> omega
    exact eq ▸ second
  obtain ⟨s, hs⟩ := A.exists_mem_of_ne_nil (by intro e; simp [e] at large)
  have hz := closed_circle s hs step zero
  have fixed := reflMem hz zero (by dsimp [zero]; omega)
  have eq : reflectAt zero zero = zero := by simp [reflectAt, rowEntry, zero]
  exact ind.1.not_mem_erase (eq ▸ fixed)

end ExtremalConnectivity.Cyclic
