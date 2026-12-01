import LeanProofs.Research.RollThree.dynamics
import LeanProofs.Research.RollThree.counts
import LeanProofs.Research.RollThree.Fiber

namespace RollThree.Dihedral

open Lean.Grind Std RollSpectrum RollSpectrum.Cells

section Algebra

variable {K : Type u} [CommRing K] {α : Type v}

/-- Time reversal on a unimodular transfer, written without division. -/
def flip (A : Mat K) : Mat K := ⟨A.d, A.b, A.c, A.a⟩

/-- Velocity reversal in position–velocity coordinates. -/
def reflectVelocity : Mat K := ⟨1, 0, 0, -1⟩

theorem flip_eq_conjugate_adj (A : Mat K) :
    flip A = reflectVelocity.mul (A.adj.mul reflectVelocity) := by
  apply Mat.ext_mat <;> simp only [flip, reflectVelocity, Mat.adj, Mat.mul] <;> grind

theorem flip_mul (A B : Mat K) : flip (A.mul B) = (flip B).mul (flip A) := by
  apply Mat.ext_mat <;> simp only [flip, Mat.mul] <;> grind

omit [CommRing K] in
theorem flip_twice (A : Mat K) : flip (flip A) = A := rfl

theorem flip_eq_one_iff (A : Mat K) : flip A = Mat.one ↔ A = Mat.one :=
  ⟨fun h => congrArg flip h, fun h => congrArg flip h⟩

theorem monodromy_reverse (f : α → Mat K) (diag : ∀ x, (f x).a = (f x).d)
    (w : List α) : monodromy f w.reverse = flip (monodromy f w) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have fixed : flip (f x) = f x :=
      Mat.ext_mat (diag x).symm rfl rfl (diag x)
    rw [List.reverse_cons, monodromy_append, monodromy_singleton, monodromy_cons, flip_mul, fixed, ih]

theorem trace_reverse (f : α → Mat K) (diag : ∀ x, (f x).a = (f x).d) (w : List α) :
    (monodromy f w.reverse).trace = (monodromy f w).trace := by
  rw [monodromy_reverse f diag]
  exact AddCommMonoid.add_comm ..

theorem one_reverse_iff (f : α → Mat K) (diag : ∀ x, (f x).a = (f x).d) (w : List α) :
    monodromy f w.reverse = Mat.one ↔ monodromy f w = Mat.one := by
  rw [monodromy_reverse f diag, flip_eq_one_iff]

private theorem rotate_split (w : List α) (i : Nat) :
    ∃ p t, w = p ++ t ∧ w.rotateLeft i = t ++ p := by
  by_cases h : w.length ≤ 1
  · exact ⟨[], w, rfl, by simp [List.rotateLeft, h]⟩
  · exact ⟨_, _, (List.take_append_drop (i % w.length) w).symm, by simp [List.rotateLeft, h]⟩

theorem trace_rotateLeft (f : α → Mat K) (w : List α) (i : Nat) :
    (monodromy f (w.rotateLeft i)).trace = (monodromy f w).trace := by
  obtain ⟨p, t, hw, hr⟩ := rotate_split w i
  rw [hr, hw, monodromy_append, monodromy_append, Mat.trace_mul_comm]

private theorem exchange_one {A B : Mat K} (hd : A.det = 1) :
    A.mul B = Mat.one ↔ B.mul A = Mat.one := by
  constructor
  · intro h
    rw [Mat.right_inverse_eq_adj hd h, Mat.adj_mul hd]
  · intro h
    have eq : B = A.adj := by
      calc
        B = B.mul (A.mul A.adj) := by rw [Mat.mul_adj hd, Mat.mul_one]
        _ = A.adj := by rw [← Mat.mul_assoc, h, Mat.one_mul]
    rw [eq, Mat.mul_adj hd]

theorem one_rotateLeft_iff (f : α → Mat K) (det : ∀ x, (f x).det = 1)
    (w : List α) (i : Nat) :
    monodromy f (w.rotateLeft i) = Mat.one ↔ monodromy f w = Mat.one := by
  obtain ⟨p, t, hw, hr⟩ := rotate_split w i
  rw [hr, hw, monodromy_append, monodromy_append]
  exact exchange_one (det_monodromy f det p)

end Algebra

/-- Orbit membership in the usual rotation/reflection normal form. -/
def InOrbit (base w : List α) : Prop :=
  ∃ i : Nat, w = base.rotateLeft i ∨ w = base.reverse.rotateLeft i

section Physical

variable {K : Type u} [Field K]

abbrev guardedMap (q r s : K) (k n : Nat) (w : List Bool) :=
  WeakCells.transfer q r s (GuardCells.guardedRealize k n w)

theorem guardedMap_eq (q r s : K) (k n : Nat) (w : List Bool) :
    guardedMap q r s k n w = monodromy (WeakCells.transferMacro q r s n) w :=
  (GuardCells.monodromy_guardedRealize _ J_pow_four k n w).trans
    (WeakCells.transfer_realize q r s n w)

variable [IsCharP K 0]

private theorem macro_diag {q : K} (hq : q ≠ 0) (r s : K) (n : Nat) (b : Bool) :
    (WeakCells.transferMacro q r s n b).a = (WeakCells.transferMacro q r s n b).d := by
  cases b with
  | false => rfl
  | true => simp only [WeakCells.transferMacro, WeakCells.V_entries q r s n hq]

private theorem macro_det {q r s : K} (hq : q ≠ 0) (hr : r ≠ 0) (hs : s*s = 3) (n : Nat)
    (b : Bool) : (WeakCells.transferMacro q r s n b).det = 1 := by
  cases b with
  | false => simp only [WeakCells.transferMacro, J, Mat.det]; grind
  | true => exact WeakCells.V_det hq hr hs n

theorem guardedMap_reverse {q : K} (hq : q ≠ 0) (r s : K) (k n : Nat) (w : List Bool) :
    guardedMap q r s k n w.reverse =
      reflectVelocity.mul ((guardedMap q r s k n w).adj.mul reflectVelocity) := by
  rw [← flip_eq_conjugate_adj, guardedMap_eq, guardedMap_eq, monodromy_reverse _ (macro_diag hq r s n)]

theorem guardedMap_det {q r s : K} (hq : q ≠ 0) (hr : r ≠ 0) (hs : s*s = 3)
    (k n : Nat) (w : List Bool) : (guardedMap q r s k n w).det = 1 := by
  rw [guardedMap_eq]
  exact det_monodromy _ (macro_det hq hr hs n) w

theorem guardedMap_orbit {q r s : K} (hq : q ≠ 0) (hr : r ≠ 0) (hs : s*s = 3)
    (k n : Nat) {base w : List Bool} (ho : InOrbit base w) :
    (guardedMap q r s k n w).trace = (guardedMap q r s k n base).trace ∧
    (guardedMap q r s k n w = Mat.one ↔ guardedMap q r s k n base = Mat.one) := by
  obtain ⟨i, h | h⟩ := ho <;> subst w <;>
    simp only [guardedMap_eq, trace_rotateLeft, one_rotateLeft_iff _ (macro_det hq hr hs n),
      trace_reverse _ (macro_diag hq r s n), one_reverse_iff _ (macro_diag hq r s n),
      iff_self, and_self]

end Physical

/-- Read one complete period in chronological order. -/
def periodList (w : BinaryWord) : List Bool := (List.range 24).map w

private def listAction (base : List Bool) (a : Fin 24) (rev : Bool) : List Bool :=
  if rev then base.reverse.rotateLeft (23 - a.val) else base.rotateLeft a.val

private theorem listAction_mem (base : List Bool) (a : Fin 24) (rev : Bool) :
    InOrbit base (listAction base a rev) := by
  cases rev
  · exact ⟨_, Or.inl rfl⟩
  · exact ⟨_, Or.inr rfl⟩

private theorem periodList_orbit {base : BinaryWord} {bits : List Bool}
    (cert : ∀ (a : Fin 24) (rev : Bool), periodList (Fiber.reindex a rev base) =
      listAction bits a rev) {w : BinaryWord} (h : Fiber.InOrbit w base) :
    InOrbit bits (periodList w) := by
  obtain ⟨a, rev, rfl⟩ := h
  rw [cert]
  exact listAction_mem ..

theorem quiet_list_orbit {w : BinaryWord} (h : Fiber.InOrbit w Fiber.quiet) :
    InOrbit quietBits (periodList w) := periodList_orbit (by decide) h

theorem growing_list_orbit {w : BinaryWord} (h : Fiber.InOrbit w Fiber.growing) :
    InOrbit growingBits (periodList w) := periodList_orbit (by decide) h

/-- The eight ordered colour bins, for every pair of offsets including repeated sites. -/
def SameThreeDeck (u v : BinaryWord) : Prop :=
  ∀ (a b : Nat) (x y z : Bool), coarseTripleCount 24 u a b x y z =
    coarseTripleCount 24 v a b x y z

private theorem diagonalBin (w : BinaryWord) (hw : CellPeriodic 24 w) (a : Nat) :
    coarseTripleCount 24 w a a true true true = naturalCorrelation 24 w a := by
  have sums (m : Nat) (f : Nat → Nat) : Substitution.siteSum m f = sumSites m f := by
    induction m with
    | zero => rfl
    | succ m ih => exact congrArg (· + f m) ih
  unfold coarseTripleCount naturalCorrelation
  rw [sums]
  apply sumSites_congr
  intro i _
  simp only [hw.at_mod]
  cases w i <;> cases w (i+a) <;> rfl

theorem threeDeck_lagTable {w : BinaryWord} (hw : CellPeriodic 24 w)
    (deck : SameThreeDeck w Fiber.quiet) : Fiber.lagTable w = Fiber.target := by
  have same : Fiber.lagTable w = Fiber.lagTable Fiber.quiet := by
    apply List.map_congr_left
    intro i _
    rw [← diagonalBin _ hw, ← diagonalBin _ Fiber.quiet_periodic]
    exact deck i i true true true
  exact same.trans (by decide)

private def orbitData (v : BinaryWord) : Prop :=
  ∀ (a : Fin 24) (rev : Bool),
    correlationTable 24 (Fiber.reindex a rev v) = correlationTable 24 Fiber.quiet

private theorem orbit_threeDeck {v w : BinaryWord} (hw : CellPeriodic 24 w)
    (ht : Fiber.lagTable w = Fiber.target) (cert : orbitData v) (ho : Fiber.InOrbit w v) :
    SameThreeDeck w Fiber.quiet := by
  have ha := Fiber.antipodal_of_table hw ht
  have hq := Fiber.antipodal_of_table Fiber.quiet_periodic (by decide)
  obtain ⟨a, rev, rfl⟩ := ho
  exact antipodal_tripleCounts_eq ha hq
    ((homometric_iff_table_eq hw Fiber.quiet_periodic).2 (cert a rev))

set_option maxHeartbeats 0 in
private theorem quiet_orbit_data : orbitData Fiber.quiet := by unfold orbitData; decide +kernel

set_option maxHeartbeats 0 in
private theorem growing_orbit_data : orbitData Fiber.growing := by unfold orbitData; decide +kernel

/-- The entire oriented three-deck fiber of the displayed quiet seed, in both directions. -/
theorem exact_threeDeck_fiber (w : BinaryWord) (hw : CellPeriodic 24 w) :
    SameThreeDeck w Fiber.quiet ↔
      (Fiber.InOrbit w Fiber.quiet ∧ ¬ Fiber.InOrbit w Fiber.growing) ∨
      (Fiber.InOrbit w Fiber.growing ∧ ¬ Fiber.InOrbit w Fiber.quiet) := by
  constructor
  · exact fun deck => (Fiber.exact_inverse_fiber w hw).mp (threeDeck_lagTable hw deck)
  · intro hc
    have ht := (Fiber.exact_inverse_fiber w hw).mpr hc
    exact hc.elim (fun h => orbit_threeDeck hw ht quiet_orbit_data h.1)
      (fun h => orbit_threeDeck hw ht growing_orbit_data h.1)

/-- Distinct chronological lists, retaining the choice of site zero. -/
def rootedOrbit (bits : List Bool) :=
  [false, true].flatMap fun rev => (List.finRange 24).map fun a => listAction bits a rev

theorem rooted_orbits_distinct :
    (rootedOrbit quietBits).length = 48 ∧ (rootedOrbit growingBits).length = 48 ∧
    (rootedOrbit quietBits ++ rootedOrbit growingBits).Nodup := by decide

section Ordered
variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

abbrev physicalMap (h : Nat) (s : K) (k n : Nat) (w : BinaryWord) :=
  periodMap h s (GuardCells.guardedRealize k n (periodList w))

theorem quiet_on_orbit {w : BinaryWord} (ho : Fiber.InOrbit w Fiber.quiet) {s : K}
    (hs : s*s = 3) (h k n : Nat) : physicalMap h s k n w = Mat.one := by
  obtain ⟨hr, _, hq⟩ := WeakCells.ratio_order (K := K) h
  have hq0 : (WeakCells.q h : K) ≠ 0 := by grind
  have hr0 := Preorder.ne_of_gt hr
  exact (guardedMap_orbit hq0 hr0 hs k n (quiet_list_orbit ho)).2.mpr
    (quiet_product hq0 hr0 hs k n)

open OrderedRing Field.IsOrdered in
theorem growing_on_orbit {w : BinaryWord} (ho : Fiber.InOrbit w Fiber.growing) {s : K}
    (hs : s*s = 3) (h k n : Nat) :
    let t := (WeakCells.q h : K)^(2*n)
    let r := (WeakCells.r h : K)
    let M := physicalMap h s k n w
    M.det = 1 ∧ M.trace = 2 + (3/4)*(t/r - r/t)^2 ∧ 2 < M.trace := by
  dsimp only
  let q := (WeakCells.q h : K)
  let r := (WeakCells.r h : K)
  let t := q^(2*n)
  obtain ⟨hr, hr1, hq⟩ := WeakCells.ratio_order (K := K) h
  have hq0 : q ≠ 0 := by dsimp [q]; grind
  have hr0 := Preorder.ne_of_gt hr
  have ht : 1 ≤ t := by
    simpa only [Semiring.pow_zero] using
      (scalar_pow_mono_exponent (Preorder.le_of_lt hq) (Nat.zero_le (2*n)))
  have ht0 : 0 < t := by grind
  have hxy : (t/r)*(r/t) = 1 := by
    have : r ≠ 0 := hr0
    have : t ≠ 0 := Preorder.ne_of_gt ht0
    grind [Field.div_eq_mul_inv]
  have hx : 1 < t/r := by
    rw [Field.div_eq_mul_inv]
    apply (lt_mul_inv_iff_mul_lt _ _ hr).mpr
    change 1*r < t
    have : r < 1 := hr1
    grind
  have hy : r/t < 1 := by
    rw [Field.div_eq_mul_inv]
    apply (mul_inv_lt_iff_lt_mul _ _ ht0).mpr
    have : r < 1 := hr1
    grind
  have gap := mul_pos (show 0 < t/r-r/t by grind) (show 0 < t/r-r/t by grind)
  have tr : (physicalMap h s k n w).trace = (3/4)*(t/r+r/t)^2 - 1 :=
    (guardedMap_orbit hq0 hr0 hs k n (growing_list_orbit ho)).1.trans
      ((growing_trace_polynomial hq0 hr0 hs k n).trans
        (congrArg (· - 1) (WeakThreshold.traceMagnitude_sq n hs)))
  refine ⟨guardedMap_det hq0 hr0 hs k n _, ?_, ?_⟩
  · change _ = 2 + (3/4)*(t/r-r/t)^2
    grind
  · grind

/-- On the full seed fiber, the physical matrix identifies the unique dihedral class. -/
theorem classify_guarded_fiber (w : BinaryWord) (hw : CellPeriodic 24 w)
    (deck : SameThreeDeck w Fiber.quiet) {s : K} (hs : s*s = 3) (h k n : Nat) :
    let M := physicalMap h s k n w
    (M = Mat.one ↔ Fiber.InOrbit w Fiber.quiet) ∧
    (2 < M.trace ↔ Fiber.InOrbit w Fiber.growing) := by
  dsimp only
  have tid : (Mat.one : Mat K).trace = 2 := by simp only [Mat.one, Mat.trace]; grind
  rcases (exact_threeDeck_fiber w hw).mp deck with ⟨hq, ng⟩ | ⟨hg, nq⟩
  · rw [quiet_on_orbit hq hs h k n, tid]
    exact ⟨⟨fun _ => hq, fun _ => rfl⟩, ⟨fun ht => by grind, fun ho => (ng ho).elim⟩⟩
  · obtain ⟨_, _, ht⟩ := growing_on_orbit hg hs h k n
    exact ⟨⟨fun he => by rw [he, tid] at ht; grind, fun ho => (nq ho).elim⟩,
      ⟨fun _ => hg, fun _ => ht⟩⟩

theorem expanding_on_orbit (sqrt : WeakThreshold.HasSquareRoots K) {w : BinaryWord}
    (ho : Fiber.InOrbit w Fiber.growing) {s : K} (hs : s*s = 3) (h k n : Nat) :
    ∃ g : K, 1 < g ∧ ∃ v : K × K, v ≠ (0, 0) ∧ ∀ j : Nat,
      (periodMap h s (List.replicate j (GuardCells.guardedRealize k n (periodList w))).flatten).act v =
        Mat.scale (g^j) v := by
  obtain ⟨hd, _, ht⟩ := growing_on_orbit ho hs h k n
  obtain ⟨g, hg, hroot⟩ := WeakThreshold.exists_expanding_root sqrt ht
  obtain ⟨v, hv, he⟩ := Damping.has_mode (M := physicalMap h s k n w) (e := g) (by grind)
  refine ⟨g, hg, v, hv, fun j => ?_⟩
  unfold periodMap WeakCells.transfer
  rw [monodromy_repeat]
  exact Mat.act_pow_of_eigen he j

end Ordered
end RollThree.Dihedral
