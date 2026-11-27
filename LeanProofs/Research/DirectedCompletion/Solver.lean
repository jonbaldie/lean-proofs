import LeanProofs.Research.DirectedCompletion.Finder
import LeanProofs.Research.DirectedCompletion.Recursive

namespace DirectedCompletion.CutTree

private def searchTree [DecidableEq V] (k : Nat) (D : Rel V) [DecidableRel D] :
    Nat → List V → Option (CutTree V)
  | fuel, U =>
    if U.length ≤ k then some .leaf else
      match fuel with
      | 0 => none
      | fuel+1 => do
        let (L,R) ← findSplit k D U
        let l ← searchTree k D fuel L
        let r ← searchTree k D fuel R
        return .split L R l r

private theorem searchTree_sound [DecidableEq V] {D : Rel V} [DecidableRel D]
    {fuel : Nat} {U : List V} {tree : CutTree V}
    (found : searchTree k D fuel U = some tree) : tree.Valid k D U := by
  induction fuel generalizing U tree with
  | zero =>
    simp only [searchTree] at found
    split at found
    · cases found; assumption
    · contradiction
  | succ f ih =>
    simp only [searchTree] at found
    split at found
    · cases found; assumption
    · cases eq : findSplit k D U with
      | none => simp [eq] at found
      | some pair =>
        obtain ⟨L,R⟩ := pair
        cases el : searchTree k D f L with
        | none => simp [eq,el] at found
        | some l =>
          cases er : searchTree k D f R with
          | none => simp [eq,el,er] at found
          | some r =>
            simp [eq,el,er] at found
            cases found
            exact ⟨findSplit_sound eq,ih el,ih er⟩

private theorem searchTree_complete [DecidableEq V] {D : Rel V} [DecidableRel D]
    {fuel : Nat} {U : List V} (enough : U.length ≤ fuel) (nd : U.Nodup) (safe : Avoid k D U) :
    ∃ tree, searchTree k D fuel U = some tree := by
  induction fuel generalizing U with
  | zero =>
    have small : U.length ≤ k := by omega
    exact ⟨.leaf,by simp [searchTree,small]⟩
  | succ f ih =>
    by_cases small : U.length ≤ k
    · exact ⟨.leaf,by simp [searchTree,small]⟩
    cases e : findSplit k D U with
    | none =>
      exact False.elim (safe U nd (fun _ h => h) ((findSplit_none_iff nd (by omega)).mp e))
    | some pair =>
      obtain ⟨L,R⟩ := pair
      have cut := findSplit_sound e
      have child {A : List V} (s : A.Sublist U) (len : A.length < U.length) :
          ∃ t, searchTree k D f A = some t := by
        exact ih (by omega) (s.nodup nd) (fun W d sub => safe W d (sub.trans s.subset))
      obtain ⟨l,el⟩ := child cut.subLeft cut.leftSmaller
      obtain ⟨r,er⟩ := child cut.subRight cut.rightSmaller
      exact ⟨.split L R l r,by simp [searchTree,small,e,el,er]⟩

def findTree [DecidableEq V] (k : Nat) (D : Rel V) [DecidableRel D] (U : List V) :=
  searchTree k D U.length U

theorem findTree_spec [DecidableEq V] {D : Rel V} [DecidableRel D] {U : List V} (nd : U.Nodup) :
    (∀ t, findTree k D U = some t → t.Valid k D U) ∧
      ((∃ t, findTree k D U = some t) ↔ Avoid k D U) :=
  ⟨fun _ found => searchTree_sound found, ⟨fun ⟨_,found⟩ => sound (searchTree_sound found),
    searchTree_complete (Nat.le_refl _) nd⟩⟩

end DirectedCompletion.CutTree

namespace DirectedCompletion

/-- Complete a graph by orienting its separator tree. For k ≤ 3 a failed
search certifies a bidirected obstruction. -/
def solve [DecidableEq V] (k : Nat) (G : Rel V) [DecidableRel G] (U : List V) :
    Option (V → V → Bool) :=
  (CutTree.findTree k G U).map fun t => t.orient G U

theorem solve_spec [DecidableEq V] {G : Rel V} [DecidableRel G]
    (simple : Simple G) (hk : k ≤ 3) {U : List V} (nd : U.Nodup) :
    (∀ arcs, solve k G U = some arcs → Completion G (BoolArc arcs) U ∧ Avoid k (BoolArc arcs) U) ∧
      (solve k G U = none ↔ ¬ Feasible k G U) := by
  obtain ⟨correct,exists_iff⟩ := CutTree.findTree_spec (D := G) (k := k) nd
  cases eq : CutTree.findTree k G U with
  | none =>
    have obstruction : ¬ Avoid k G U := fun h => by
      obtain ⟨t,found⟩ := exists_iff.mpr h
      simp [eq] at found
    simp [solve,eq,recursive_completion_iff simple hk nd,obstruction]
  | some t =>
    have ok := CutTree.orient_spec simple hk t (correct _ eq)
    have yes : Feasible k G U := ⟨_,ok⟩
    refine ⟨?_,by simp [solve,eq,yes]⟩
    intro f found
    simp [solve,eq] at found
    exact found ▸ ok

end DirectedCompletion
