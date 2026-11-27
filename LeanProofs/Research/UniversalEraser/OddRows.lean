import LeanProofs.Research.UniversalEraser.OddCheck
import LeanProofs.Research.UniversalEraser.Templates

namespace LeanProofs.Research.UniversalEraser
open LeanProofs.Results.EraserFork LeanProofs.Research.ProtectedEraser
open Odd

namespace Odd

/-- Each member is a set of prefix lengths relative to the cut five positions before 5k. -/
def rows (k : Nat) : List (List Nat) :=
  if k%2 = 0 then [[0],[2],[4],[5,9],[6,8,10]] else [[0],[1,9],[4],[5,9],[6,10]]

def initialOK (w : Word) : Bool :=
  (targets 4).all fun t => (rows 4).any fun row =>
    row.all fun j => keep (w.take (15+j)) t

def transferOK (w : Word) (k : Nat) : Bool :=
  (rows k).all fun row => ([.a,.b,.c] : Word).all fun x =>
    (rows (k+1)).any fun next => next.all fun j => row.any fun i =>
      decide (i ≤ 5+j) && keep ((w.drop i).take (5+j-i)) [x]

def finishOK (w : Word) : Bool :=
  (rows 4).all fun row => (targets 2 ++ targets 3).all fun t =>
    row.any fun i => keep (w.drop i) t

def fiveOK (w : Word) : Bool := (targets 4 ++ targets 5).all (keep w)

end Odd

end LeanProofs.Research.UniversalEraser
