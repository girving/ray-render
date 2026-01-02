import Render.Area

/-!
## Simple command line option parsing
-/

variable {α : Type}
variable {m : Type → Type} [Monad m] [MonadExcept IO.Error m]

/-- Monad for command line option parsing that edits `args` -/
def Args (α : Type) : Type := List String → IO (List String × α)

instance : Monad Args where
  pure x := fun args ↦ pure (args, x)
  bind f g := fun args ↦ do
    let (args, x) ← f args
    let (args, y) ← g x args
    pure (args, y)

instance : MonadExcept IO.Error Args where
  throw e := fun _ ↦ throw e
  tryCatch b h := fun args ↦ do
    try b args
    catch e => h e args

def Args.stringFlag (short : Char) (long : String) : Args (Option String) := loop [] where
  loop (rev : List String) : List String → IO (List String × Option String)
    | [] => pure (rev.reverse, none)
    | x :: xs =>
      if x = "-" ++ short.toString ∨ x == "--" ++ long then
        match xs with
        | [] => throw (IO.userError ("Missing value for --" ++ long))
        | y :: ys => pure (rev.reverse ++ ys, some y)
      else
        loop (x :: rev) xs

class ParseArg (α : Type) where
  parse {m : Type → Type} [Monad m] [MonadExcept IO.Error m] : (name : String) → String → m α

def parseNat (name s : String) : m ℕ :=
  match s.toNat? with
  | some n => pure n
  | none => throw (IO.userError ("Invalid " ++ name ++ ": " ++ s ++ ", expected ℕ"))

def parseRat (name s : String) (ty : String := "ℚ") : m ℚ :=
  let parts := s.splitOn "/"
  let e := throw (IO.userError ("Invalid " ++ name ++ ": " ++ s ++ ", expected " ++ ty))
  match parts with
  | [n] =>
    match n.toInt? with
    | some i => pure i
    | none => e
  | [n, d] =>
    match n.toInt?, d.toNat? with
    | some num, some den =>
      if den = 0 then e
      else pure (num / den)
    | _, _ => e
  | _ => e

def parseDyadic (name s : String) : m Dyadic := do
  let q ← parseRat name s "Dyadic"
  let d := q.toDyadic 1000
  if d.toRat = q then pure d
  else throw (IO.userError ("Invalid " ++ name ++ ": " ++ s ++ " is a non-dyadic rational"))

instance : ParseArg String := ⟨fun _ s ↦ pure s⟩
instance : ParseArg ℕ := ⟨parseNat⟩
instance : ParseArg ℚ := ⟨parseRat⟩
instance : ParseArg Dyadic := ⟨parseDyadic⟩

instance (α : Type) [LE α] [Zero α] [DecidableLE α] [ParseArg α] : ParseArg { x : α // 0 ≤ x } where
  parse name s := do
    let x : α ← ParseArg.parse name s
    if x0 : 0 ≤ x then pure ⟨x, x0⟩
    else throw (IO.userError ("Invalid " ++ name ++ ": " ++ s ++ " is negative"))

def Args.optional (short : Char) (long : String) (α : Type) [ParseArg α] : Args (Option α) := do
  let s ← stringFlag short long
  s.mapM (ParseArg.parse long)

def Args.required (short : Char) (long : String) (α : Type) [ParseArg α] : Args α := do
  match ← optional short long α with
  | some x => pure x
  | none => throw (IO.userError ("Missing required flag -" ++ short.toString ++ " / --" ++ long))

def Args.default (short : Char) (long : String) (default : α) [ParseArg α] : Args α := do
  (← optional short long α).getDM (pure default)
