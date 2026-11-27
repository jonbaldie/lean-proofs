import LeanProofs.Research.UniversalEraser.EvenTable
import LeanProofs.Research.UniversalEraser.Gap

namespace LeanProofs.Research.UniversalEraser

open LeanProofs.Results.EraserFork Even

private theorem readLetters_cons (f : Int → Letter) (a : Int) (m : Nat) :
    readLetters f a (m+1) = f a :: readLetters f (a+1) m := by
  rw [Nat.add_comm, readLetters_append]
  simp [readLetters, List.range_succ]

/-- An invariant on the cut after the k-th survivor excludes the target if it
excludes every erasable final suffix. Positions count the letters consumed. -/
theorem reject_by_cuts (src dst : Int → Letter) (len n : Nat) (allowed : Nat → Nat → Prop)
    (initial : allowed 0 0)
    (edge : ∀ k p q : Nat, k < n → p < q → q ≤ len → allowed k p →
      Steps (readLetters src p (q-p-1)) [] → src (q-1 : Nat) = dst k → allowed (k+1) q)
    (finish : ∀ p, p ≤ len → allowed n p → ¬ Steps (readLetters src p (len-p)) []) :
    ¬ Steps (readLetters src 0 len) (readLetters dst 0 n) := by
  have exclude (r k p : Nat) (total : k+r = n) (bounded : p ≤ len) (ok : allowed k p) :
      ¬ GapRun (readLetters src p (len-p)) (readLetters dst k r) := by
    induction r generalizing k p with
    | zero =>
      intro run
      exact finish p bounded (by simpa [← total] using ok) run.steps
    | succ r ih =>
      rw [readLetters_cons]
      intro run
      generalize hs : readLetters src (p : Int) (len-p) = s at run
      cases run with
      | @cons gap rest _ x erased tail =>
        have l := congrArg List.length hs
        simp only [readLetters_length, List.length_append, List.length_cons] at l
        let q := p+gap.length+1
        have pq : p < q := by dsimp [q]; omega
        have ql : q ≤ len := by dsimp [q]; omega
        have parts := readLetters_append src (p : Int) gap.length (rest.length+1)
        rw [show gap.length + (rest.length+1) = len-p by omega, hs, readLetters_cons] at parts
        have same := List.append_inj_right parts (by simp)
        obtain ⟨letter, remaining⟩ := List.cons.inj same
        have g := List.append_inj_left parts (by simp)
        have next := edge k p q (by omega) pq ql ok (by simpa [show q-p-1 = gap.length by dsimp [q]; omega, ← g] using erased)
          (by simpa [show q-1 = p+gap.length by rfl] using letter.symm)
        apply ih (k+1) q (by omega) ql next
        rw [remaining] at tail
        simpa [q, show len-(p+gap.length+1) = rest.length by omega] using tail
  intro h
  exact exclude n 0 0 (by simp) (by omega) initial (by simpa using steps_iff_gapRun.mp h)

private theorem phase_comparison (k r : Nat) (size : 6 ≤ k+r) (even : (k+r)%2 = 0) (more : 0 < r) :
    6 ≤ leftPhase k+rightPhase r ∧ (leftPhase k+rightPhase r)%2 = 0 ∧ 0 < rightPhase r := by
  obtain ⟨_, km, ke⟩ := left_spec k
  obtain ⟨_, rm, re⟩ := right_spec r
  exact ⟨by omega, by omega, by omega⟩

private theorem admitted_phase (a b : Bool) (k r : Nat) (z : Int) :
    (admitted a b k r z ↔ admitted a b (leftPhase k) (rightPhase r) z) ∧
    (admitted a b (k+1) (r-1) z ↔ admitted a b (leftPhase k+1) (rightPhase r-1) z) := by
  obtain ⟨_, km, ke⟩ := left_spec k
  obtain ⟨_, _, re⟩ := right_spec r
  constructor <;> apply admitted_congr <;> omega

private theorem edge_bounds (k r : Nat) (i j : Int) (lo : -3 ≤ i) (hi : j ≤ 7)
    (valid : 0 ≤ 5*(k:Int)+i) (fits : 5+j ≤ 5*(r:Int)+4) :
    0 ≤ 5*(leftPhase k:Int)+i ∧ 5+j ≤ 5*(rightPhase r:Int)+4 := by
  have := (left_spec k).2.2
  have := (right_spec r).2.2
  constructor <;> omega

private theorem propagate (a b : Bool) {k r : Nat} {i j : Int}
    (size : 6 ≤ k+r) (even : (k+r)%2 = 0) (more : 0 < r)
    (valid : 0 ≤ 5*(k:Int)+i) (later : i < 5+j) (fits : 5+j ≤ 5*(r:Int)+4)
    (old : admitted a b k r i) (letter : templateLetter a b (k+r) (5*(k:Int)+(4+j)) = nextLetter a b k r)
    (erase : Steps (relativeGap a b k r i j) []) : admitted a b (k+1) (r-1) j := by
  by_cases far : 7 < j
  · exact Or.inl ⟨by omega,far⟩
  apply Classical.byContradiction
  intro missing
  have lo := admitted_lower old
  let u : Fin 10 := ⟨leftPhase k, (left_spec k).1⟩
  let v : Fin 7 := ⟨rightPhase r, (right_spec r).1⟩
  let ii : Fin 15 := ⟨(i+3).toNat, by omega⟩
  let jj : Fin 15 := ⟨(j+7).toNat, by omega⟩
  obtain ⟨sz,par,pos⟩ := phase_comparison k r size even more
  have checked := edge_table a b u v sz par pos ii jj
  have ai : (ii.val:Int)-3 = i := by dsimp [ii]; omega
  have aj : (jj.val:Int)-7 = j := by dsimp [jj]; omega
  simp only [localEdge, u, v, ai, aj] at checked
  have oe := (admitted_phase a b k r i).1.mp old
  have ne := (not_congr (admitted_phase a b k r j).2).mp missing
  have upper : j ≤ 7 := by omega
  have low : -3 ≤ 4+j := by omega
  rw [edge_letter a b k r (4+j) low (by omega), next_phase a b k r] at letter
  obtain ⟨valid',fits'⟩ := edge_bounds k r i j lo upper valid fits
  have no := checked valid' later fits' oe letter ne
  have yes := reaches_iff.mpr erase
  rw [relativeGap_phase a b k r i j lo (by omega), no] at yes
  contradiction

theorem even_template_misses (a b : Bool) (n : Nat) (size : 6 ≤ n) (even : n%2 = 0) :
    ¬ Steps (template a b n) (evenMissing a b n) := by
  apply reject_by_cuts _ _ _ _ (fun k p => admitted a b k (n-k) ((p:Int)-5*(k:Int)))
  · apply Or.inr
    simp [offsetsAt]
  · intro k p q kn pq ql old erase letter
    let r := n-k
    let i := (p:Int)-5*(k:Int)
    let j := (q:Int)-5*((k+1:Nat):Int)
    have tot : k+r = n := by dsimp [r]; omega
    have g : relativeGap a b k r i j = readLetters (templateLetter a b n) p (q-p-1) := by
      unfold relativeGap
      rw [tot, show 5*(k:Int)+i = (p:Int) by dsimp [i]; omega,
        show (4+j-i).toNat = q-p-1 by dsimp [i,j]; omega]
    change admitted a b (k+1) (n-(k+1)) j
    rw [show n-(k+1) = r-1 by dsimp [r]; omega]
    apply propagate a b (k := k) (r := r) (i := i) (j := j) (by omega) (by omega) (by omega) (by dsimp [i]; omega)
      (by dsimp [i,j]; omega) (by dsimp [r,j]; omega) old _ (g ▸ erase)
    rw [tot, show 5*(k:Int)+(4+j) = ((q-1:Nat):Int) by dsimp [j]; omega]
    simpa [r] using letter
  · intro p pl old erase
    simp only [Nat.sub_self] at old
    have z : (p:Int)-5*(n:Int) = -3 ∧ b = false := by
      rcases old with far | near
      · omega
      · simp [offsetsAt, show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega] at near
        cases b <;> simp_all
    obtain ⟨z, rfl⟩ := z
    have checked := terminal_table a ⟨leftPhase n, (left_spec n).1⟩
      (by change 4 ≤ leftPhase n; have := (left_spec n).2.2; omega) (by change leftPhase n%2 = 0; have := (left_spec n).2.1; omega)
    have yes : reaches (relativeGap a false n 0 (-3) 0) [] := by
      apply reaches_iff.mpr
      unfold relativeGap
      rw [show 5*(n:Int)+(-3) = (p:Int) by omega, Nat.add_zero]
      simpa [show 5*n+4-p = 7 by omega] using erase
    rw [relativeGap_phase a false n 0 (-3) 0 (by decide) (by decide)] at yes
    exact Bool.noConfusion (yes.symm.trans checked)

end LeanProofs.Research.UniversalEraser
