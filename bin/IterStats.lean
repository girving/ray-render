import Render.DiscIter
import Render.Args

/-!
## Print statistics about `Disc`-based Mandelbrot iteration
-/

def usage := "Usage: iter-stats [-s <precision>] [-n <iterations>] [-r <radius>]"

def main (args : List String) : IO Unit := do
  let (args, s) ← Args.required 's' "precision" ℕ args
  let (args, n) ← Args.required 'n' "iterations" ℕ args
  let (args, ⟨t, t0⟩) ← Args.required 't' "threshold" { x : Dyadic // 0 ≤ x } args
  let (args, ⟨r, r0⟩) ← Args.required 'r' "radius" { x : Dyadic // 0 ≤ x } args
  let (args, ⟨e, e0⟩) ← (Args.default 'e' "error" (⟨0, rfl⟩ : { x : Dyadic // 0 ≤ x })) args
  let (args, p) ← Args.default 'p' "dyadic-precision" 128 args
  match args with
  | _ :: _ => throw (IO.userError usage)
  | [] => pure ()
  let b := bounds p s t r e t0 r0 e0 n
  let f : Dyadic → String := fun x ↦ reprStr (x.toDecimal.prec 5 true)
  let g : ℚ → String := fun x ↦ reprStr ((Interval.ofRat x).decimalBall.c.prec 5 true)
  for k in Array.finRange n do
    let e0 := b[k.val - 1].e.toRat
    let e1 := b[k].e
    IO.println s!"iter {k}: r {f b[k].r} e {f e1}, e ratio {g (e1.toRat / e0)}"
