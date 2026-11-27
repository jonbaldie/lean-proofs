import LeanProofs.Research.ButterflyRewiring.Basic

namespace ButterflyRewiring

def blocks (t : Triple) : List Kind :=
  List.replicate t.a .ab ++ List.replicate t.a .cd ++
  List.replicate t.b .ac ++ List.replicate t.b .bd ++
  List.replicate t.c .ad ++ List.replicate t.c .bc

theorem realizes_blocks (t : Triple) : Realizes (blocks t) t := by
  intro e
  cases e <;> simp [blocks, Triple.count, List.count_replicate, beq_iff_eq]

theorem perm_blocks {w : List Kind} {t : Triple} (hw : Realizes w t) :
    w.Perm (blocks t) :=
  List.perm_iff_count.mpr fun e => (hw e).trans ((realizes_blocks t) e).symm

theorem blocks_length (t : Triple) :
    (blocks t).length = 2 * (t.a + t.b + t.c) := by
  simp [blocks]
  omega

private theorem selected_le (p : Kind → Bool) {u v : List Kind} (len : u.length = v.length) :
    u.countP p ≤ v.countP p + removed u v := by
  induction u generalizing v with
  | nil => simp
  | cons x xs ih =>
    cases v with
    | nil => simp at len
    | cons y ys =>
      have h := ih (by simpa using len : xs.length = ys.length)
      have per : (if p x then 1 else 0) ≤ (if p y then 1 else 0) + x.cost y := by
        by_cases eq : x = y
        · subst y; omega
        · have pos : 0 < x.cost y := by
            cases x <;> cases y <;> first | exact (eq rfl).elim | decide
          split <;> omega
      simp only [List.countP_cons, removed]
      omega

theorem dist_le_removed {u v : List Kind} {s t : Triple}
    (hs : Realizes u s) (ht : Realizes v t) (len : u.length = v.length) :
    s.dist t ≤ removed u v := by
  let p (e : Kind) := decide (t.count e < s.count e)
  have h := selected_le p len
  have hu := perm_blocks hs
  have hv := perm_blocks ht
  rw [hu.countP_eq p, hv.countP_eq p] at h
  have totals := hu.length_eq.symm.trans (len.trans hv.length_eq)
  rw [blocks_length, blocks_length] at totals
  simp only [blocks, List.countP_append, List.countP_replicate, p, Triple.count] at h
  unfold Triple.dist
  by_cases a : t.a < s.a <;> by_cases b : t.b < s.b <;> by_cases c : t.c < s.c <;>
    simp [a, b, c] at h <;> omega

private def common (s t : Triple) : Triple := ⟨min s.a t.a, min s.b t.b, min s.c t.c⟩

private def excess (s t : Triple) : Triple := ⟨s.a-t.a, s.b-t.b, s.c-t.c⟩

private theorem realizes_split (s t : Triple) :
    Realizes (blocks (common s t) ++ blocks (excess s t)) s := by
  intro e
  rw [List.count_append, realizes_blocks, realizes_blocks]
  cases e <;> simp [common, excess, Triple.count] <;> omega

private theorem count_excess (s t : Triple) (e : Kind) :
    (excess s t).count e = s.count e - t.count e := by cases e <;> rfl

private theorem distinct_cost {s t : Triple} {x y : Kind}
    (hx : x ∈ blocks (excess s t)) (hy : y ∈ blocks (excess t s)) : x.cost y = 1 := by
  have h₁ := List.count_pos_iff.mpr hx
  have h₂ := List.count_pos_iff.mpr hy
  rw [realizes_blocks, count_excess] at h₁ h₂
  cases x <;> cases y <;> first | rfl | (simp [Triple.count] at h₁ h₂; omega)

private theorem removed_unit {u v : List Kind} (len : u.length = v.length)
    (unit : ∀ x ∈ u, ∀ y ∈ v, x.cost y = 1) : removed u v = u.length := by
  induction u generalizing v with
  | nil => rfl
  | cons x xs ih =>
    cases v with
    | nil => simp at len
    | cons y ys =>
      have ht := ih (by simpa using len : xs.length = ys.length)
        (fun a ha b hb => unit a (by simp [ha]) b (by simp [hb]))
      simp only [removed, List.length_cons, unit x (by simp) y (by simp), ht]
      omega

private theorem removed_common (w u v : List Kind) :
    removed (w ++ u) (w ++ v) = removed u v := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    have eq : x.cost x = 0 := by cases x <;> rfl
    simpa [removed, eq] using ih

theorem exists_optimal (s t : Triple) (h : s.a + s.b + s.c = t.a + t.b + t.c) :
    ∃ u v : List Kind, Realizes u s ∧ Realizes v t ∧ removed u v = s.dist t := by
  have symm : common s t = common t s := by simp [common, Nat.min_comm]
  refine ⟨_, _, realizes_split s t, realizes_split t s, ?_⟩
  rw [← symm, removed_common]
  have len : (blocks (excess s t)).length = (blocks (excess t s)).length := by
    simp only [blocks_length, excess]
    omega
  rw [removed_unit len (fun _ hx _ hy => distinct_cost hx hy), blocks_length]
  simp only [excess, Triple.dist]
  omega

end ButterflyRewiring
