import LeanProofs.Research.FourIntervals.WallCheck

namespace FourIntervals.Replay
open Lean Elab Tactic

/-- A reverse preorder scan reduces each split and its children to a single tree. -/
private def readTree (lines : List String) : Except String Tree := do
  let mut stack : List Tree := []
  for line in lines.reverse do
    if line == "." then
      stack := Tree.leaf :: stack
    else
      let some [i,j,p,q] := (line.splitOn " ").mapM String.toNat?
        | throw s!"invalid split {line}"
      let l :: r :: tail := stack | throw "missing subtree"
      stack := Tree.fork i j p q l r :: tail
  let [tree] := stack | throw "incomplete certificate"
  return tree

private def reflTrue : Expr := mkApp2 (mkConst `Eq.refl [.succ .zero]) (mkConst `Bool) (mkConst `Bool.true)

/-- The elaborator supplies concrete child matrices. Definitional equality checks
    each child against its parent, and checks each leaf against the length bound. -/
private def proof (m : Matrix) : Tree → Expr
  | .leaf => mkApp2 (mkConst `FourIntervals.Checked.leaf) (toExpr m) reflTrue
  | .fork i j p q l r =>
    mkAppN (mkConst `FourIntervals.Checked.fork) #[toExpr m, toExpr i, toExpr j, toExpr p, toExpr q,
      reflTrue, proof (cut m i j p q) l, proof (cut m j i q p) r]

def check (m : Matrix) (data : String) : TacticM Unit := do
  let lines := data.trimAscii.toString.splitOn "\n"
  match readTree lines with
  | .ok tree =>
    (← getMainGoal).assign (proof m tree)
    replaceMainGoal []
  | .error err => throwError "{err}"

private def size : Tree → Nat
  | .leaf => 1
  | .fork _ _ _ _ l r => size l + size r

private def lines : Tree → List String
  | .leaf => ["."]
  | .fork i j p q l r => s!"{i} {j} {p} {q}" :: (lines l ++ lines r)

/-- Divide the certificate into declarations so the kernel can discard each
    batch's arithmetic reductions before starting the next. -/
private def emit (name : Name) (m : Matrix) (t : Tree) : Command.CommandElabM Unit := do
  let decl := mkIdent name
  let rows ← m.mapM fun r => do
    let entries := r.toArray.map fun x => Syntax.mkNumLit (toString x.toNat)
    `([$[$entries],*])
  let mat ← `([$[$(rows.toArray)],*])
  if size t ≤ 24 then
    let data := quote (String.intercalate "\n" (lines t))
    Command.elabCommand (← `(theorem $decl : FourIntervals.Checked $mat := by
      run_tac FourIntervals.Replay.check $mat $data))
  else
    match t with
    | .leaf => throwError "unreachable leaf"
    | .fork i j p q l r =>
      let left := name.appendAfter "L"
      let right := name.appendAfter "R"
      emit left (cut m i j p q) l
      emit right (cut m j i q p) r
      Command.elabCommand (← `(theorem $decl : FourIntervals.Checked $mat :=
        FourIntervals.Checked.fork (i := $(quote i)) (j := $(quote j))
          (p := $(quote p)) (q := $(quote q)) (by decide) $(mkIdent left) $(mkIdent right)))

def certify (name : Name) (m : Matrix) (data : String) : Command.CommandElabM Unit := do
  match readTree (data.trimAscii.toString.splitOn "\n") with
  | .ok tree => emit name m tree
  | .error err => throwError "{err}"

end FourIntervals.Replay
