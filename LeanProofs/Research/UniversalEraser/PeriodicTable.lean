import LeanProofs.Research.UniversalEraser.Scale

namespace LeanProofs.Research.UniversalEraser

open LeanProofs.Results.EraserFork

/-- The bi-infinite repetition of the fifteen-letter source block. -/
def period (i : Int) : Letter :=
  ([.a, .b, .a, .b, .a, .c, .a, .c, .a, .c, .b, .c, .b, .c, .b] : Word)[(i % 15).toNat]?.getD .a

/-- The half-open factor starting at `i` and ending just before `j`. -/
def factor (i j : Int) : Word :=
  (List.range (j - i).toNat).map fun (k : Nat) => period (i + Int.ofNat k)

def offsets : List Int := [-6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4]

/-- Each listed position is a deletion index in the word left by the previous move. -/
private abbrev GapCertificate := (Int × Int) × List Nat

private def arcCertificates : List GapCertificate := [
  ((-6, -5), [1, 0]), ((-6, -2), [1, 0, 0]), ((-6, -1), [1, 1, 0]), ((-6, 0), [1, 0, 1, 0]),
  ((-6, 1), [0, 1, 1, 0]), ((-6, 2), [1, 1, 0, 0]), ((-6, 3), [0, 2, 1, 1, 0]),
  ((-6, 4), [0, 1, 1, 0, 0]),
  ((-5, -6), [0]), ((-5, -3), [0, 0]), ((-5, -1), [0, 1, 0]), ((-5, 0), [0, 0, 0]),
  ((-5, 1), [1, 2, 1, 0]), ((-5, 2), [0, 1, 0, 0]), ((-5, 3), [0, 0, 0, 0]),
  ((-5, 4), [0, 1, 0, 1, 0]),
  ((-4, -5), [0]), ((-4, -2), [0, 0]), ((-4, 0), [0, 1, 0]), ((-4, 3), [0, 1, 0, 0]),
  ((-4, 4), [0, 1, 1, 0]),
  ((-3, 1), [1, 1, 0]), ((-3, 3), [2, 1, 1, 0]), ((-3, 4), [1, 1, 0, 0]),
  ((-2, -6), []), ((-2, -3), [0]), ((-2, -1), [1, 0]), ((-2, 0), [0, 0]), ((-2, 2), [1, 0, 0]),
  ((-2, 3), [0, 0, 0]), ((-2, 4), [1, 0, 1, 0]),
  ((-1, -5), []), ((-1, -2), [0]), ((-1, 0), [1, 0]), ((-1, 3), [1, 0, 0]), ((-1, 4), [1, 1, 0]),
  ((0, -4), []), ((0, -1), [0]), ((0, 2), [0, 0]), ((0, 4), [0, 1, 0]),
  ((1, -3), []), ((1, 0), [0]), ((1, 3), [0, 0]),
  ((2, -2), []),
  ((3, -1), []), ((3, 2), [0]), ((3, 4), [1, 0]),
  ((4, 0), []), ((4, 3), [0])]

def arcs : List (Int × Int) := arcCertificates.map Prod.fst

private def endCertificates : List GapCertificate := [
  ((-6, 3), [1, 0, 0]), ((-6, 4), [1, 1, 0]), ((-6, 5), [1, 0, 1, 0]),
  ((-6, 8), [0, 2, 1, 1, 0]), ((-6, 9), [0, 1, 1, 0, 0]), ((-6, 10), [0, 1, 1, 1, 0]),
  ((-5, 4), [0, 1, 0]), ((-5, 5), [0, 0, 0]), ((-5, 8), [0, 0, 0, 0]),
  ((-5, 9), [0, 1, 0, 1, 0]), ((-5, 10), [0, 0, 0, 1, 0]),
  ((-4, 3), [0, 0]), ((-4, 5), [0, 1, 0]), ((-4, 8), [0, 1, 0, 0]), ((-4, 9), [0, 1, 1, 0]),
  ((-4, 10), [0, 1, 0, 1, 0]),
  ((-3, 8), [2, 1, 1, 0]), ((-3, 9), [1, 1, 0, 0]), ((-3, 10), [1, 1, 1, 0]),
  ((-2, 4), [1, 0]), ((-2, 5), [0, 0]), ((-2, 8), [0, 0, 0]), ((-2, 9), [1, 0, 1, 0]),
  ((-2, 10), [0, 0, 1, 0]),
  ((-1, 3), [0]), ((-1, 5), [1, 0]), ((-1, 8), [1, 0, 0]), ((-1, 9), [1, 1, 0]),
  ((-1, 10), [1, 0, 1, 0]),
  ((0, 4), [0]), ((0, 9), [0, 1, 0]), ((0, 10), [0, 0, 0]),
  ((1, 5), [0]), ((1, 8), [0, 0]), ((1, 10), [0, 1, 0]),
  ((2, 3), []),
  ((3, 4), []), ((3, 9), [1, 0]), ((3, 10), [0, 0]),
  ((4, 5), []), ((4, 8), [0]), ((4, 10), [1, 0])]

def ends : List (Int × Int) := endCertificates.map Prod.fst

/-- Row 0 is the initial family. Rows 4 and 5 alternate after the transient. -/
def families : List (List (List Int)) := [
  [[-1]],
  [[-5, 3], [-2], [0, 4]],
  [[-6], [-4], [-1, 3], [0, 2, 4]],
  [[-5, 3], [-2], [-1, 3], [0, 4]],
  [[-6], [-4], [-2], [-1, 3], [0, 2, 4]],
  [[-6], [-5, 3], [-2], [-1, 3], [0, 4]]]

def terminalTests : List (Nat × Int) :=
  [(0, 9), (1, 4), (1, 8), (2, 3), (2, 9), (3, 4),
   (3, 10), (4, 5), (5, 10), (4, 9), (5, 4)]

def nextFamily (k : Nat) := if k = 5 then 4 else k + 1

def nextEndpoints (s : List Int) (x : Letter) :=
  offsets.filter fun j => period j == x && s.any (fun i => arcs.contains (i, j))

def familyCheck : Bool :=
  (List.range 6).all fun k =>
    (families[k]?.getD []).all fun s =>
      ([.a, .b, .c] : Word).all fun x =>
        (families[nextFamily k]?.getD []).any fun t =>
          t.all (nextEndpoints s x).contains

def terminalCheck : Bool :=
  terminalTests.all fun (k, u) =>
    (families[k]?.getD []).all fun s => s.any fun j => ends.contains (j, u)

theorem checked_family : familyCheck = true := by decide

theorem checked_terminal : terminalCheck = true := by decide

private def eraseHead (w : Word) : Option {v : Word // Steps w v} :=
  match w with
  | x :: y :: rest =>
    if h : x = y then
      some ⟨rest, by subst y; exact .tail (Step.pair [] rest x) (.refl _)⟩
    else
      match rest with
      | z :: tail =>
        if he : x = z then
          some ⟨tail, by subst z; exact .tail (Step.sandwich [] tail x y h) (.refl _)⟩
        else none
      | [] => none
  | _ => none

private def eraseAt (w : Word) (i : Nat) : Option {v : Word // Steps w v} :=
  (eraseHead (w.drop i)).map fun ⟨v, h⟩ =>
    ⟨w.take i ++ v, by simpa using Steps.context (w.take i) [] h⟩

private def replay (w : Word) : List Nat → Bool
  | [] => w.isEmpty
  | i :: rest =>
    match eraseAt w i with
    | none => false
    | some next => replay next.val rest

private theorem replay_sound (w : Word) (indices : List Nat) (h : replay w indices = true) :
    Steps w [] := by
  induction indices generalizing w with
  | nil =>
    cases w with
    | nil => exact .refl _
    | cons => contradiction
  | cons i rest ih =>
    simp only [replay] at h
    split at h
    · contradiction
    · rename_i next hn
      exact next.property.trans (ih _ h)

private def checkGap (shift : Int) (c : GapCertificate) : Bool :=
  let (i, j) := c.1
  decide (i < j + shift) && replay (factor (i + 1) (j + shift)) c.2

private theorem checked_gap_sound (shift : Int) (certificates : List GapCertificate)
    (check : certificates.all (checkGap shift) = true) (p : Int × Int)
    (h : p ∈ certificates.map Prod.fst) :
    p.1 < p.2 + shift ∧ Steps (factor (p.1 + 1) (p.2 + shift)) [] := by
  obtain ⟨⟨⟨i, j⟩, script⟩, hm, rfl⟩ := List.mem_map.mp h
  have success := List.all_eq_true.mp check _ hm
  simp only [checkGap, Bool.and_eq_true, decide_eq_true_eq] at success
  exact ⟨success.1, replay_sound _ _ success.2⟩

theorem arcs_sound (p : Int × Int) (h : p ∈ arcs) :
    p.1 < p.2 + 5 ∧ Steps (factor (p.1 + 1) (p.2 + 5)) [] :=
  checked_gap_sound 5 arcCertificates (by decide) p h

theorem ends_sound (p : Int × Int) (h : p ∈ ends) :
    p.1 < p.2 ∧ Steps (factor (p.1 + 1) p.2) [] := by
  simpa using checked_gap_sound 0 endCertificates (by decide) p h

end LeanProofs.Research.UniversalEraser
