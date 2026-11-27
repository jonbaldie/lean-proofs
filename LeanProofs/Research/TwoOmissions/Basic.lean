import Std

namespace TwoOmissions

abbrev Q (n : Nat) := Fin n

/-- The singular letter of a normalized binary DFA, with its nontrivial fiber. -/
structure Automaton (n : Nat) where
  a : Q n → Q n
  p : Q n
  q : Q n
  t : Q n
  ne : p ≠ q
  miss : ∀ x, (a x).val ≠ 0
  dup : ∀ x, a x = t ↔ x = p ∨ x = q
  single : ∀ y : Q n, y.val ≠ 0 → y ≠ t → ∃ x, a x = y ∧ ∀ z, a z = y → z = x

variable {n : Nat}

theorem thirdState (hn : 3 ≤ n) (x y : Q n) : ∃ z, z ≠ x ∧ z ≠ y := by
  let a : Q n := ⟨0, by omega⟩
  let b : Q n := ⟨1, by omega⟩
  let c : Q n := ⟨2, by omega⟩
  by_cases h : a ≠ x ∧ a ≠ y
  · exact ⟨a, h⟩
  by_cases h' : b ≠ x ∧ b ≠ y
  · exact ⟨b, h'⟩
  refine ⟨c, ?_⟩
  simp only [ne_eq, Fin.ext_iff, a, b, c] at *
  omega

def zero (A : Automaton n) : Q n := ⟨0, Nat.zero_lt_of_lt A.p.isLt⟩
def rot (x : Q n) (k : Nat) : Q n :=
  ⟨(x.val + k) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩

theorem rot_zero (x : Q n) : rot x 0 = x := Fin.ext (by simp [rot, Nat.mod_eq_of_lt x.isLt])

theorem rot_add (x : Q n) (i j : Nat) : rot (rot x i) j = rot x (i+j) := by
  apply Fin.ext
  simp [rot, Nat.mod_add_mod, Nat.add_assoc]

private theorem rot_cancel (x : Q n) (j : Nat) : rot (rot x j) (n - j%n) = x := by
  apply Fin.ext
  have h := Nat.mod_lt j (Nat.zero_lt_of_lt x.isLt)
  change ((x.val + j) % n + (n - j%n)) % n = x.val
  rw [← Nat.add_mod_mod x.val j n, Nat.mod_add_mod, Nat.add_assoc,
    Nat.add_sub_of_le (Nat.le_of_lt h), Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]

theorem rot_inj {x y : Q n} (j : Nat) : rot x j = rot y j ↔ x = y := by
  constructor
  · intro h
    simpa only [rot_cancel] using congrArg (fun z => rot z (n - j%n)) h
  · rintro rfl
    rfl

theorem rot_surj (y : Q n) (j : Nat) : ∃ x, rot x j = y := by
  refine ⟨rot y (n - j%n), ?_⟩
  rw [rot_add, Nat.add_comm, ← rot_add, rot_cancel]

def empty : Q n → Prop := fun _ => False
def one (x : Q n) : Q n → Prop := fun z => z = x
def pair (x y : Q n) : Q n → Prop := fun z => z = x ∨ z = y
def stepA (A : Automaton n) (H : Q n → Prop) : Q n → Prop :=
  fun y => ∀ x, A.a x = y → H x
def stepB (H : Q n → Prop) : Q n → Prop := fun y => ∀ x, rot x 1 = y → H x

theorem stepB_rot (H : Q n → Prop) (x : Q n) : stepB H (rot x 1) ↔ H x := by
  constructor
  · exact fun h => h x rfl
  · intro h z hz
    exact (rot_inj 1).mp hz ▸ h

inductive Reach (A : Automaton n) : Nat → (Q n → Prop) → Prop where
  | start : Reach A 0 empty
  | a : Reach A k H → Reach A (k+1) (stepA A H)
  | b : Reach A k H → Reach A (k+1) (stepB H)

def Complete (A : Automaton n) := ∀ H : Q n → Prop, (∃ x, ¬ H x) → ∃ k, Reach A k H

/-- A defect-one map with duplicate one and exclusion zero that preserves reachability of images. -/
def UnitEdge (A : Automaton n) := ∃ (f : Q n → Q n) (p q : Q n),
  (∀ {k H}, Reach A k H → ∃ l, Reach A l (fun y => ∀ x, f x = y → H x)) ∧
  p ≠ q ∧ (∀ x, (f x).val ≠ 0) ∧ (f p).val = 1 ∧ (f q).val = 1 ∧
  (∀ y : Q n, y.val ≠ 0 → ∃ x, f x = y)

variable {A : Automaton n} {k : Nat} {H : Q n → Prop}

theorem rotateReach {G : Q n → Prop} (h : Reach A k H) (j : Nat)
    (he : ∀ x, G (rot x j) ↔ H x) : Reach A (k+j) G := by
  induction j generalizing G with
  | zero =>
    have e : G = H := funext fun x => propext (by simpa [rot_zero] using he x)
    simpa [e] using h
  | succ j ih =>
    let F := fun x => G (rot x 1)
    have hF : Reach A (k+j) F := ih (G := F) (fun x => by simpa [F, rot_add] using he x)
    have e : stepB F = G := by
      funext y
      obtain ⟨x, rfl⟩ := rot_surj y 1
      exact propext (stepB_rot F x)
    exact e ▸ Reach.b hF

theorem rotatePair {x y : Q n} {j : Nat} (h : Reach A k (pair x y)) :
    Reach A (k+j) (pair (rot x j) (rot y j)) :=
  rotateReach h j (fun z => by simp only [pair, rot_inj])

theorem pImage (A : Automaton n) : A.a A.p = A.t := (A.dup _).2 (.inl rfl)
theorem qImage (A : Automaton n) : A.a A.q = A.t := (A.dup _).2 (.inr rfl)

theorem uniqueInput {x z : Q n} (hx : A.a x ≠ A.t) (hz : A.a z = A.a x) : z = x := by
  obtain ⟨u, _, hu⟩ := A.single (A.a x) (A.miss x) hx
  exact (hu z hz).trans (hu x rfl).symm

theorem stepA_zero (A : Automaton n) (H : Q n → Prop) : stepA A H (zero A) :=
  fun x hx => (A.miss x (congrArg Fin.val hx)).elim

theorem singletonReach (A : Automaton n) (x : Q n) : Reach A (1+x.val) (one x) := by
  have e : stepA A empty = one (zero A) := by
    funext y
    apply propext
    constructor
    · intro hy
      apply Classical.byContradiction
      intro hn
      have hn' : y.val ≠ 0 := fun h => hn (Fin.ext h)
      by_cases ht : y = A.t
      · exact hy A.p ((pImage A).trans ht.symm)
      · obtain ⟨z, hz, _⟩ := A.single y hn' ht
        exact hy z hz
    · rintro rfl
      exact stepA_zero A _
  have hr : Reach A 1 (one (zero A)) := e ▸ Reach.a Reach.start
  have hx : rot (zero A) x.val = x := Fin.ext (by simp [rot, zero, Nat.mod_eq_of_lt x.isLt])
  apply rotateReach hr
  intro z
  change rot z x.val = x ↔ z = zero A
  exact (Iff.of_eq (congrArg (fun t => rot z x.val = t) hx.symm)).trans (rot_inj _)

theorem pairReach (A : Automaton n) (x : Q n) (hp : x ≠ A.p) (hq : x ≠ A.q) :
    Reach A (2+x.val) (pair (zero A) (A.a x)) := by
  have ht : A.a x ≠ A.t := fun h => ((A.dup _).1 h).elim hp hq
  have e : stepA A (one x) = pair (zero A) (A.a x) := by
    funext y
    apply propext
    constructor
    · intro h
      by_cases hz : y.val = 0
      · exact .inl (Fin.ext hz)
      · apply Or.inr
        by_cases hyt : y = A.t
        · exact (hp (h A.p ((pImage A).trans hyt.symm)).symm).elim
        · obtain ⟨u, hu, _⟩ := A.single y hz hyt
          exact hu.symm.trans (congrArg A.a (h u hu))
    · rintro (rfl | rfl)
      · exact stepA_zero A _
      · exact fun z hz => uniqueInput ht hz
  have h := e ▸ Reach.a (singletonReach A x)
  simpa only [Nat.add_right_comm 1 x.val 1] using h

theorem dupReach (A : Automaton n) (h : Reach A k (pair A.p A.q)) :
    Reach A (k+1) (pair (zero A) A.t) := by
  have e : stepA A (pair A.p A.q) = pair (zero A) A.t := by
    funext y
    apply propext
    constructor
    · intro hy
      by_cases hz : y.val = 0
      · exact .inl (Fin.ext hz)
      · by_cases ht : y = A.t
        · exact .inr ht
        · obtain ⟨x, hx, _⟩ := A.single y hz ht
          exact .inr (hx.symm.trans ((A.dup x).2 (hy x hx)))
    · rintro (rfl | rfl)
      · exact stepA_zero A _
      · exact fun x hx => (A.dup x).1 hx
  exact e ▸ Reach.a h

end TwoOmissions
