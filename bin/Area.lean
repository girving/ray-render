import Render.Area
import Render.Args

/-!
## Area computations with optional traces
-/

def main (args : List String) : IO Unit := do
  let (args, trace) ← Args.optional 't' "trace" String args
  let (d, n) ← match args with
    | [d, n] => pure (d, n)
    | _ => throw (IO.userError "Usage: area [-t] <depth> <iterations>")
  let d ← parseNat "depth" d
  let n ← parseNat "iterations" n
  let print := fun a : Dyadic ↦ IO.println ("area ≤ " ++ repr a ++ " (" ++ repr a.toFloat ++ ")")
  match trace with
  | none =>
    let a := upper_area d n
    print a
  | some path =>
    let (a, t) := upper_area_sample d n
    print a
    IO.println ("Writing trace to " ++ path)
    IO.FS.writeFile path (Lean.toJson t).compress
