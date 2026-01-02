import Mathlib.Data.List.Iterate
import Mathlib.Tactic.Cases
import Interval.Approx.Dyadic
import Ray.Misc.Bound
import Render.Disc
import Render.Dyadic
import Render.Vector

/-!
## Mandelbrot iteration using `Disc`

We require exact `c` for simplicity, and since we only need this case.
-/

open Metric (ball)

variable {α β : Type}
variable {p s n : ℕ} {t r e : Dyadic}

/-!
### Growth rate of radius and error as we iterate

We define both exact and dyadic upper bound versions.
-/

/-- Squared norm threshold to know that we escape radius `t`, given `normSq` error `e` -/
def threshold (s : ℕ) (t e : Dyadic) : ℕ :=
  ((t ^ 2 + e) <<< s).ceil.toNat

/-- Approximate ounds for Mandelbrot iteration -/
structure Bound (s : ℕ) (t : Dyadic) where
  /-- Upper bound on `r` -/
  r : Dyadic
  /-- Upper bound on `e` -/
  e : Dyadic
  /-- `r` is nonnegative -/
  r0 : 0 ≤ r
  /-- `e` is nonnegative -/
  e0 : 0 ≤ e
  /-- Squared norm threshold to know that we escape radius `t`, given `normSq` error `e` -/
  th : ℕ
  /-- We store the threshold for speed, but actually it is recomputable on the fly -/
  th_eq : th = threshold (2 * s) t (2 * r * e + e ^ 2)

attribute [bound] Bound.r0 Bound.e0

/-- Bounds at the start of iteration -/
def Bound.start (s : ℕ) (t r e : Dyadic) (r0 : 0 ≤ r) (e0 : 0 ≤ e) : Bound s t :=
  ⟨r, e, r0, e0, threshold (2 * s) t (2 * r * e + e ^ 2), rfl⟩

/-- Error bound on squared norm -/
def Bound.e2 (b : Bound s t) : Dyadic :=
  2 * b.r * b.e + b.e ^ 2

/-- Bounds at the next iteration -/
def Bound.step (p : ℕ) (r : Dyadic) (r0 : 0 ≤ r) (b : Bound s t) : Bound s t :=
  -- The threshold check keeps radius small
  let th := (b.th : Dyadic).sqrtUp p >>> s
  let r := (th ^ 2 + r + Dyadic.ceil_sqrt2_inv p >>> s).roundUp p
  let e := (2 * th * b.e + b.e ^ 2 + 0 + Dyadic.ceil_sqrt2_inv p >>> s).roundUp p
  { r := r
    e := e
    r0 := Dyadic.roundUp_nonneg (add_nonneg (add_nonneg (by bound) r0) (by bound))
    e0 := by
      simp only [add_zero, e]
      exact Dyadic.roundUp_nonneg (add_nonneg (add_nonneg (by bound) (by bound)) (by bound))
    th := threshold (2 * s) t (2 * r * e + e ^ 2)
    th_eq := rfl }

/-- All bounds needed for a particular iteration -/
structure Bounds (s : ℕ) (t r e : Dyadic) (n : ℕ) where
  p : ℕ
  b : Vector (Bound s t) n
  t0 : 0 ≤ t
  r0 : 0 ≤ r
  e0 : 0 ≤ e
  b_eq : ∀ k (kn : k < n), b[k] = (Bound.step p r r0)^[k] (Bound.start s t r e r0 e0)

attribute [bound_forward] Bounds.t0 Bounds.r0 Bounds.e0

instance : GetElem (Bounds s t r e n) ℕ (Bound s t) (fun _ k ↦ k < n) where
  getElem b k kn := b.b[k]'kn
lemma Bounds.getElem_def (b : Bounds s t r e n) (k : ℕ) (kn : k < n) : b[k] = b.b[k]'kn := rfl

/-- Infinite stream of `Bound`, marked noncomputable because it's slow -/
noncomputable def Bounds.b' (b : Bounds s t r e n) (k : ℕ) : Bound s t :=
  (Bound.step b.p r b.r0)^[k] (Bound.start s t r e b.r0 b.e0)
noncomputable instance : CoeFun (Bounds s t r e n) (fun _ ↦ ℕ → Bound s t) where
  coe b := b.b'
lemma Bounds.apply_eq (b : Bounds s t r e n) (k : ℕ) :
    b k = (Bound.step b.p r b.r0)^[k] (Bound.start s t r e b.r0 b.e0) := rfl
@[simp] lemma Bounds.b_eq_apply_nat (b : Bounds s t r e n) (k : ℕ) (kn : k < n) : b[k] = b k := by
  simp only [b.b_eq, getElem_def, apply_eq]
@[simp] lemma Bounds.b_eq_apply_fin (b : Bounds s t r e n) (k : Fin n) : b[k] = b k := by
  simp only [Fin.getElem_fin, getElem_def, apply_eq, b.b_eq k]

/-- Fast computation of iteration bounds -/
def bounds (p s : ℕ) (t r e : Dyadic) (t0 : 0 ≤ t) (r0 : 0 ≤ r) (e0 : 0 ≤ e) (n : ℕ) :
    Bounds s t r e n where
  p := p
  b := Vector.iterate (Bound.step p r r0) (Bound.start s t r e r0 e0) n
  t0 := t0
  r0 := r0
  e0 := e0
  b_eq := by simp

/-- Exact radius, needed for `Disc` types -/
noncomputable def Bounds.r' (b : Bounds s t r e n) : ℕ → ℝ
  | 0 => r
  | k + 1 => (b k).th / 2 ^ (2 * s) + r + (√2)⁻¹ / 2 ^ s

/-- Exact radius, needed for `Disc` types -/
noncomputable def Bounds.e' (b : Bounds s t r e n) : ℕ → ℝ
  | 0 => e
  | k + 1 => 2 * (√(b k).th / 2 ^ s) * b.e' k + b.e' k ^ 2 + 0 + (√2)⁻¹ / 2 ^ s

/-- The squared error bound is the same as the square error bound -/
noncomputable def Bounds.e2' (b : Bounds s t r e n) (k : ℕ) : ℝ :=
  2 * b.r' k * b.e' k + b.e' k ^ 2

-- Our iterated bounds are nonnegative
@[bound] lemma Bounds.r'_nonneg (b : Bounds s t r e n) (k : ℕ) : 0 ≤ b.r' k := by
  induction' k <;> simp only [Bounds.r'] <;> bound
@[bound] lemma Bounds.e'_nonneg (b : Bounds s t r e n) (k : ℕ) : 0 ≤ b.e' k := by
  induction' k <;> simp only [Bounds.e'] <;> bound
@[bound] lemma Bounds.e2'_nonneg (b : Bounds s t r e n) (k : ℕ) : 0 ≤ b.e2' k := by
  simp only [Bounds.e2']; bound

@[bound] lemma Bounds.le_r_nat (b : Bounds s t r e n) (k : ℕ) : b.r' k ≤ (b k).r := by
  induction' k with k h
  · simp [Bounds.apply_eq, r', Bound.start]
  · simp only [r', apply_eq, Function.iterate_succ_apply', Bound.step, add_zero]
    refine Dyadic.le_roundUp_of_le ?_
    simp [div_pow, ← pow_mul, mul_comm s, ← Dyadic.toReal_def]
    bound

@[bound] lemma Bounds.le_e_nat (b : Bounds s t r e n) (k : ℕ) : b.e' k ≤ (b k).e := by
  induction' k with k h
  · simp [Bounds.apply_eq, e', Bound.start]
  · have le_r := b.le_r_nat k
    simp only [e', apply_eq, Function.iterate_succ_apply', Bound.step, add_zero] at le_r ⊢
    exact Dyadic.le_roundUp_of_le (by simp [← Dyadic.toReal_def]; bound)

@[bound] lemma Bounds.le_r (b : Bounds s t r e n) (k : ℕ) (kn : k < n) : b.r' k ≤ b[k].r := by
  simp only [b_eq_apply_nat]; bound
@[bound] lemma Bounds.le_e (b : Bounds s t r e n) (k : ℕ) (kn : k < n) : b.e' k ≤ b[k].e := by
  simp only [b_eq_apply_nat]; bound

/-!
### Mandelbrot iteration of `Disc`
-/

/-- The result of `Disc` iteration -/
inductive Bounds.Iter (b : Bounds s t r e n) where
  /-- We hit the iteration limit. Return steps taken and final (unescaped) iterate. -/
  | limit : (z : Disc s (b.r' n) (b.e' n)) → b.Iter
  /-- We escaped the desired radius. Return steps taken, final (escaped) iterate `z`, `z.sqr`, and
      the squared norm of `z`. -/
  | escape : (k : ℕ) → k < n → (z : Disc s (b.r' k) (b.e' k)) →
      (z2 : Disc (2 * s) (b.r' k ^ 2) (b.e2' k)) →
      (zq : NormSq (2 * s) (b.r' k ^ 2) (b.e2' k)) →
      z2 = z.sqr → zq = z.normSq → b.Iter

/-- Inner iteration loop -/
def Bounds.iterate' (b : Bounds s t r e n) (c : Disc (2 * s) r 0) (k : ℕ)
    (z : Disc s (b.r' k) (b.e' k)) : (i : ℕ) → k + i = n → b.Iter
  | 0, _ =>
    have kn : k = n := by omega
    .limit (z.cast (by rw [kn]) (by rw [kn]))
  | i + 1, _ =>
    let zn := z.normSq
    if h : b[k].th < zn.a then .escape k (by omega) z z.sqr zn rfl rfl else
    have le : ‖z.val‖ ≤ √b[k].th / 2 ^ s := by simpa [zn, z.a_normSq_le_iff_norm_le] using h
    let w := ((z.small le).sqr + c).lower s (by omega)
    have re : (√↑b[k].th / 2 ^ s) ^ 2 + ↑r + (√2)⁻¹ / 2 ^ s = b.r' (k + 1) := by
      simp only [b_eq_apply_nat, r', div_pow, ← pow_mul, mul_comm s,
        Real.sq_sqrt (Nat.cast_nonneg _)]
    b.iterate' c (k + 1) (w.cast re (by simp [Bounds.e'])) i (by omega)

/-- Iterate until we escape a given radius, as measured by `t = thresholds ...` -/
def Bounds.iterate (b : Bounds s t r e n) (c : Disc (2 * s) r 0) (z : Disc s r e) : b.Iter :=
  b.iterate' c 0 z n (by omega)
