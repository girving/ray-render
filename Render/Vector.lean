import Mathlib.Data.List.Iterate

/-!
## Vector utilities
-/

variable {α β : Type}

/-- Construct a `Vector` step by step -/
def Vector.iterate (f : α → α) (x : α) (n : ℕ) : Vector α n :=
  let l := List.iterate f x n
  let a := l.toArray
  ⟨a, by simp [a, l]⟩

/-- `Vector.iterate`, but provide the index. This is not optimised: it thinks it does modulus
internally even though it doesn't need to. -/
def Vector.iterateIdx (n : ℕ) (f : Fin n → α → α) (x : α) : Vector α n :=
  if n0 : n = 0 then n0 ▸ #v[] else
  let l := List.iterate (fun p : ℕ × α ↦ (p.1 + 1, f (@Fin.ofNat n (.mk n0) p.1) p.2)) (0, x) n
  let a := (l.map (·.2)).toArray
  ⟨a, by simp [a, l]⟩

@[simp] lemma Vector.getElem_iterate {f : α → α} {x : α} {n k : ℕ} {kk : k < n} :
    (Vector.iterate f x n)[k] = f^[k] x := by
  simp [iterate]
