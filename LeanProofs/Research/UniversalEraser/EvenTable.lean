import LeanProofs.Research.UniversalEraser.Templates
import LeanProofs.Research.UniversalEraser.Finite

namespace LeanProofs.Research.UniversalEraser.Even

open LeanProofs.Results.EraserFork

private def baseTarget (alt : Bool) (i : Int) : Letter :=
  if i ≤ 0 then .c
  else
    let index := ((i-1)%6).toNat
    if alt then ([.c,.c,.b,.b,.a,.a] : Word)[index]?.getD .a
    else ([.a,.a,.b,.b,.c,.c] : Word)[index]?.getD .a

def nextLetter (alt variant : Bool) (k r : Nat) : Letter :=
  baseTarget alt (if variant && decide (r = 1) then (k:Int)-1 else k)

/-- The missing target starts with C and continues with repeated pairs.
The modified ending repeats the penultimate target letter. -/
def evenMissing (alt variant : Bool) (n : Nat) : Word :=
  readLetters (fun i => nextLetter alt variant i.toNat (n-i.toNat)) 0 n

def offsetsAt (alt variant : Bool) (k r : Nat) : List Int :=
  if k = 0 then [0]
  else if k = 1 then (if alt then [1,5] else [1,5,7])
  else if k = 2 && alt then [0,6]
  else if r = 0 then (if variant then [] else [-3])
  else if variant && r = 1 then [2,4]
  else if variant && r = 2 then [-3,5,7]
  else if k%2 = 0 then [-3,6] else [1,5,7]

def admitted (alt variant : Bool) (k r : Nat) (z : Int) : Prop :=
  (k ≠ 0 ∧ 7 < z) ∨ z ∈ offsetsAt alt variant k r

private instance (a b : Bool) (k r : Nat) (z : Int) : Decidable (admitted a b k r z) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∨ _))

theorem admitted_lower {a b : Bool} {k r : Nat} {z : Int} (h : admitted a b k r z) :
    -3 ≤ z := by
  rcases h with h | h
  · omega
  · unfold offsetsAt at h
    repeat' split at h
    all_goals simp_all <;> omega

theorem admitted_congr (a b : Bool) {k r u v : Nat} (z : Int)
    (eqk : k = u ∨ (3 ≤ k ∧ 3 ≤ u)) (eqr : r = v ∨ (3 ≤ r ∧ 3 ≤ v))
    (modk : k%6 = u%6) : admitted a b k r z ↔ admitted a b u v z := by
  simp only [admitted, offsetsAt, ne_eq, show (k = 0) = (u = 0) by apply propext; omega,
    show (k = 1) = (u = 1) by apply propext; omega,
    show (k = 2) = (u = 2) by apply propext; omega,
    show (r = 0) = (v = 0) by apply propext; omega,
    show (r = 1) = (v = 1) by apply propext; omega,
    show (r = 2) = (v = 2) by apply propext; omega,
    show k%2 = u%2 by omega]

def leftPhase (k : Nat) : Nat := if k < 4 then k else 4+(k-4)%6

def rightPhase (r : Nat) : Nat := if r < 5 then r else 5+(r-5)%2

theorem left_spec (k : Nat) : leftPhase k < 10 ∧ leftPhase k%6 = k%6 ∧
    (leftPhase k = k ∨ 4 ≤ k ∧ 4 ≤ leftPhase k) := by
  unfold leftPhase
  split <;> omega

theorem right_spec (r : Nat) : rightPhase r < 7 ∧ rightPhase r%2 = r%2 ∧
    (rightPhase r = r ∨ 5 ≤ r ∧ 5 ≤ rightPhase r) := by
  unfold rightPhase
  split <;> omega

private theorem local_normal (a : Bool) {i j : Int} (m : i%15 = j%15) (side : 10 ≤ i ↔ 10 ≤ j) :
    normalLetter a i = normalLetter a j := by
  have e : (i-10)%15 = (j-10)%15 := by omega
  simp [normalLetter, side, period, m, e]

theorem edge_letter (a b : Bool) (k r : Nat) (d : Int) (lo : -3 ≤ d) (hi : d ≤ 11) :
    templateLetter a b (k+r) (5*(k:Int)+d) =
    templateLetter a b (leftPhase k+rightPhase r) (5*(leftPhase k:Int)+d) := by
  obtain ⟨_, km, ke⟩ := left_spec k
  have re := (right_spec r).2.2
  have side : (5*((k+r:Nat):Int)-10 ≤ 5*(k:Int)+d) ↔
      (5*((leftPhase k+rightPhase r:Nat):Int)-10 ≤ 5*(leftPhase k:Int)+d) := by omega
  simp only [templateLetter, side]
  split
  · rename_i used
    simp only [Bool.and_eq_true, decide_eq_true_eq] at used
    have er : rightPhase r = r := by omega
    rw [er] at *
    have atEnd (j : Int) (hj : 0 ≤ j) :
        normalLetter a (5*((k+r:Nat):Int)-10+j) =
        normalLetter a (5*((leftPhase k+r:Nat):Int)-10+j) := by
      apply local_normal a <;> omega
    rw [show 5*(k:Int)+d-(5*((k+r:Nat):Int)-10) =
        5*(leftPhase k:Int)+d-(5*((leftPhase k+r:Nat):Int)-10) by omega,
      atEnd 1 (by decide), atEnd 5 (by decide)]
    rw [show normalLetter a (5*((k+r:Nat):Int)-10) = normalLetter a (5*((leftPhase k+r:Nat):Int)-10)
      by simpa using atEnd 0 (by decide)]
  · apply local_normal a <;> omega

theorem next_phase (a b : Bool) (k r : Nat) :
    nextLetter a b k r = nextLetter a b (leftPhase k) (rightPhase r) := by
  obtain ⟨_, km, ke⟩ := left_spec k
  obtain ⟨_, _, re⟩ := right_spec r
  simp only [nextLetter, show (r = 1) = (rightPhase r = 1) by apply propext; omega]
  split <;> apply (show ∀ (i j : Int), (i ≤ 0 ↔ j ≤ 0) → (i-1)%6=(j-1)%6 →
      baseTarget a i = baseTarget a j from fun i j side same => by simp [baseTarget, side, same])
  all_goals omega

def relativeGap (a b : Bool) (k r : Nat) (i j : Int) :=
  readLetters (templateLetter a b (k+r)) (5*(k:Int)+i) (4+j-i).toNat

theorem relativeGap_phase (a b : Bool) (k r : Nat) (i j : Int)
    (hi : -3 ≤ i) (hj : j ≤ 7) :
    relativeGap a b k r i j = relativeGap a b (leftPhase k) (rightPhase r) i j := by
  apply List.map_congr_left
  intro m hm
  have hm' := List.mem_range.mp hm
  change templateLetter a b (k+r) (5*(k:Int)+i+m) =
    templateLetter a b (leftPhase k+rightPhase r) (5*(leftPhase k:Int)+i+m)
  rw [Int.add_assoc, Int.add_assoc]
  apply edge_letter <;> omega

def localEdge (a b : Bool) (k r : Nat) (i j : Int) : Prop :=
  0 ≤ 5*(k:Int)+i → i < 5+j → 5+j ≤ 5*(r:Int)+4 →
  admitted a b k r i →
  templateLetter a b (k+r) (5*(k:Int)+(4+j)) = nextLetter a b k r →
  ¬ admitted a b (k+1) (r-1) j → reaches (relativeGap a b k r i j) [] = false

private instance (a b : Bool) (k r : Nat) (i j : Int) : Decidable (localEdge a b k r i j) := by
  unfold localEdge
  infer_instance

private def rowChecked (a b : Bool) (k r : Nat) : Bool :=
  if 6 ≤ k+r ∧ (k+r)%2 = 0 ∧ 0 < r then
    (List.range 15).all fun u =>
      (List.range 15).all fun v => decide (localEdge a b k r ((u:Int)-3) ((v:Int)-7))
  else true

private def tableChecked (a b : Bool) : Bool :=
  (List.range 10).all fun k => (List.range 7).all fun r => rowChecked a b k r

private theorem checked_ff : tableChecked false false = true := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 0 in
  decide +kernel

private theorem checked_ft : tableChecked false true = true := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 0 in
  decide +kernel

private theorem checked_tf : tableChecked true false = true := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 0 in
  decide +kernel

private theorem checked_tt : tableChecked true true = true := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 0 in
  decide +kernel

theorem edge_table : ∀ a b : Bool, ∀ (k : Fin 10) (r : Fin 7), 6 ≤ k.val+r.val →
    (k.val+r.val)%2 = 0 → 0 < r.val → ∀ i j : Fin 15,
      localEdge a b k.val r.val (i.val-3 : Int) (j.val-7 : Int) := by
  intro a b k r hk hr pos i j
  have h : tableChecked a b := by
    cases a <;> cases b
    · exact checked_ff
    · exact checked_ft
    · exact checked_tf
    · exact checked_tt
  simp only [tableChecked, List.all_eq_true, List.mem_range] at h
  have row := h k.val k.isLt r.val r.isLt
  have ok : 6 ≤ k.val+r.val ∧ (k.val+r.val)%2 = 0 ∧ 0 < r.val := ⟨hk,hr,pos⟩
  rw [rowChecked, ite_eq_left ok] at row
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at row
  exact row i.val i.isLt j.val j.isLt

theorem terminal_table : ∀ a : Bool, ∀ k : Fin 10, 4 ≤ k.val → k.val%2 = 0 →
    reaches (relativeGap a false k.val 0 (-3) 0) [] = false := by decide +kernel

end LeanProofs.Research.UniversalEraser.Even
