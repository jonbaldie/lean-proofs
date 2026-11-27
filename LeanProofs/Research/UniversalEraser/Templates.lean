import LeanProofs.Research.UniversalEraser.Periodic

namespace LeanProofs.Research.UniversalEraser

open LeanProofs.Results.EraserFork

def readLetters (f : Int → Letter) (start : Int) (len : Nat) : Word :=
  (List.range len).map (fun (i : Nat) => f (start + i))

@[simp] theorem readLetters_length (f : Int → Letter) (a : Int) (n : Nat) :
    (readLetters f a n).length = n := by simp [readLetters]

theorem readLetters_append (f : Int → Letter) (a : Int) (m n : Nat) :
    readLetters f a (m+n) = readLetters f a m ++ readLetters f (a+m) n := by
  simp only [readLetters, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [Int.add_assoc]

def normalLetter (alt : Bool) (i : Int) : Letter :=
  if alt && decide (10 ≤ i) then
    ([.b,.a,.b,.a,.b,.c,.b,.c,.b,.c,.a,.c,.a,.c,.a] : Word)[((i-10)%15).toNat]?.getD .a
  else period i

def templateLetter (alt variant : Bool) (n : Nat) (i : Int) : Letter :=
  let endStart := 5*(n : Int)-10
  if variant && decide (endStart ≤ i) then
    let x := normalLetter alt endStart
    let y := normalLetter alt (endStart+1)
    let t := normalLetter alt (endStart+5)
    ([x,y,x,y,t,x,t,x,t,x,y,x,y,x] : Word)[(i-endStart).toNat]?.getD .a
  else normalLetter alt i

/-- The two choices of beginning and two choices of ending in the odd classification. -/
def template (alt variant : Bool) (n : Nat) : Word :=
  readLetters (templateLetter alt variant n) 0 (5*n+4)

@[simp] theorem template_length (alt variant : Bool) (n : Nat) :
    (template alt variant n).length = 5*n+4 := readLetters_length ..

/-- Past the two ends, a shift of six blocks preserves both the alphabet phase
and the parity of the number of target letters. -/
def phase (k : Nat) : Nat := if k < 12 then k else 12+k%6

theorem phase_spec (k : Nat) : phase k < 18 ∧ phase k % 6 = k % 6 ∧
    (phase k = k ∨ (12 ≤ k ∧ 12 ≤ phase k)) := by
  unfold phase
  split <;> omega

private theorem normal_congr (alt : Bool) {i j : Int}
    (phaseEq : i % 15 = j % 15) (side : 10 ≤ i ↔ 10 ≤ j) :
    normalLetter alt i = normalLetter alt j := by
  have h : (i-10) % 15 = (j-10) % 15 := by omega
  simp [normalLetter, side, period, phaseEq, h]

theorem template_local (alt variant : Bool) (k r : Nat) (d : Int) (lo : -30 ≤ d) (hi : d ≤ 30) :
    templateLetter alt variant (k+r) (5*(k:Int)+d) =
    templateLetter alt variant (phase k + phase r) (5*(phase k:Int)+d) := by
  obtain ⟨_, km, ke⟩ := phase_spec k
  obtain ⟨_, rm, re⟩ := phase_spec r
  have residue (m : Nat) : (5*(m:Int)) % 15 = (5*(phase m:Int)) % 15 := by
    have h := (phase_spec m).2.1
    omega
  have rk := residue k
  have rr := residue r
  have endMod (a : Int) :
      (5*((k+r:Nat):Int)-10+a)%15 = (5*((phase k + phase r:Nat):Int)-10+a)%15 := by
    omega
  have endLetter (a : Int) (h : 0 ≤ a) :
      normalLetter alt (5*((k+r:Nat):Int)-10+a) =
      normalLetter alt (5*((phase k + phase r:Nat):Int)-10+a) := by
    apply normal_congr alt (endMod a)
    rcases ke with ek | ek <;> rcases re with er | er <;> omega
  have side : (5*((k+r:Nat):Int)-10 ≤ 5*(k:Int)+d) ↔
      (5*((phase k+phase r:Nat):Int)-10 ≤ 5*(phase k:Int)+d) := by
    rcases re with er | er <;> omega
  simp only [templateLetter, side]
  split
  · rename_i used
    simp only [Bool.and_eq_true, decide_eq_true_eq] at used
    have er : phase r = r := by rcases re with h | h <;> omega
    have idx : 5*(k:Int)+d-(5*((k+r:Nat):Int)-10) =
        5*(phase k:Int)+d-(5*((phase k+phase r:Nat):Int)-10) := by omega
    rw [idx, endLetter 1 (by decide), endLetter 5 (by decide)]
    rw [show normalLetter alt (5*((k+r:Nat):Int)-10) =
        normalLetter alt (5*((phase k+phase r:Nat):Int)-10) by simpa using endLetter 0 (by decide)]
  · apply normal_congr alt (by omega)
    rcases ke with ek | ek <;> omega

end LeanProofs.Research.UniversalEraser
