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

/-!
### Growth rate of radius and error as we iterate

We define both exact and dyadic upper bound versions.
-/

/-- Squared norm threshold to know that we escape radius `t`, given `normSq` error `e` -/
def threshold (s : ℤ) (t e : Dyadic) : ℕ :=
  ((t ^ 2 + e) <<< s).ceil.toNat

/-- Approximate bounds for Mandelbrot iteration -/
structure Bound where
  /-- `z` precision -/
  s : ℤ
  /-- `dz` precisio, which will vary per iteration -/
  ds : ℤ
  /-- Escape threshold (when we stop the iteration) -/
  t : Dyadic
  /-- Upper bound on `z` radius -/
  r : Dyadic
  /-- Upper bound on `z` error -/
  e : Dyadic
  /-- Upper bound on `dz` radius`-/
  dr : Dyadic
  /-- Upper bound on `dz` error`-/
  de : Dyadic
  -- Nonnegativity
  s0 : 0 ≤ s
  r0 : 0 ≤ r
  e0 : 0 ≤ e
  dr0 : 0 ≤ dr
  de0 : 0 ≤ de
  /-- Squared norm threshold to know that we escape radius `t`, given `normSq` error `e` -/
  th : ℕ
  /-- We store the threshold for speed, but actually it is recomputable on the fly -/
  th_eq : th = threshold (2 * s) t (2 * r * e + e ^ 2)

attribute [bound] Bound.r0 Bound.e0 Bound.dr0 Bound.de0

/-- Bounds at the start of iteration -/
def Bound.start (s ds : ℤ) (t r e dr de : Dyadic) (s0 : 0 ≤ s) (r0 : 0 ≤ r) (e0 : 0 ≤ e)
    (dr0 : 0 ≤ dr) (de0 : 0 ≤ de) : Bound :=
  ⟨s, ds, t, r, e, dr, de, s0, r0, e0, dr0, de0, threshold (2 * s) t (2 * r * e + e ^ 2), rfl⟩

/-- Error bound on squared norm -/
def Bound.e2 (b : Bound) : Dyadic :=
  2 * b.r * b.e + b.e ^ 2

/-- Bounds at the next iteration -/
def Bound.step (p : ℕ) (s : ℤ) (r : Dyadic) (r0 : 0 ≤ r) (b : Bound) : Bound :=
  -- The threshold check keeps radius small
  let th := (b.th : Dyadic).sqrtUp p >>> s
  let r := (th ^ 2 + r + Dyadic.ceil_sqrt2_inv p >>> s).roundUp p
  let e := (2 * th * b.e + b.e ^ 2 + 0 + Dyadic.ceil_sqrt2_inv p >>> s).roundUp p
  { s := b.s
    ds := sorry
    t := b.t
    r := r
    e := e
    dr := (2 * th * b.dr + 1).roundUp p
    de := (2 * th * b.de + b.dr * (2 * b.e) + 2 * b.e * b.de + 0).roundUp p
    s0 := b.s0
    r0 := Dyadic.roundUp_nonneg (add_nonneg (add_nonneg (by bound) r0) (by bound))
    e0 := by
      simp only [add_zero, e, th]
      exact Dyadic.roundUp_nonneg (add_nonneg (add_nonneg (by bound) (by bound)) (by bound))
    dr0 := Dyadic.roundUp_nonneg (add_nonneg (by bound) (by bound))
    de0 := by
      simp only [add_zero]
      exact Dyadic.roundUp_nonneg (add_nonneg (add_nonneg (by bound) (by bound)) (by bound))
    th := threshold (2 * b.s) b.t (2 * r * e + e ^ 2)
    th_eq := rfl }

/-- All bounds needed for a particular iteration -/
structure Bounds where
  p : ℕ
  s : ℤ
  ds : ℤ
  t : Dyadic
  r : Dyadic
  e : Dyadic
  dr : Dyadic
  de : Dyadic
  n : ℕ
  b : Vector Bound n
  s0 : 0 ≤ s
  t0 : 0 ≤ t
  r0 : 0 ≤ r
  e0 : 0 ≤ e
  dr0 : 0 ≤ dr
  de0 : 0 ≤ de
  b_eq : ∀ k (kn : k < n), b[k] =
    (Bound.step p s r r0)^[k] (Bound.start s ds t r e dr de s0 r0 e0 dr0 de0)

attribute [bound_forward] Bounds.t0 Bounds.r0 Bounds.e0 Bounds.dr0 Bounds.de0

instance : GetElem Bounds ℕ Bound (fun b k ↦ k < b.n) where
  getElem b k kn := b.b[k]'kn
lemma Bounds.getElem_def (b : Bounds) (k : ℕ) (kn : k < b.n) : b[k] = b.b[k]'kn := rfl

/-- Infinite stream of `Bound`, marked noncomputable because it's slow -/
noncomputable def Bounds.b' (b : Bounds) (k : ℕ) : Bound :=
  (Bound.step b.p b.s b.r b.r0)^[k]
    (Bound.start b.s b.ds b.t b.r b.e b.dr b.de b.s0 b.r0 b.e0 b.dr0 b.de0)
noncomputable instance : CoeFun Bounds (fun _ ↦ ℕ → Bound) where
  coe b := b.b'
lemma Bounds.apply_eq (b : Bounds) (k : ℕ) :
    b k = (Bound.step b.p b.s b.r b.r0)^[k]
      (Bound.start b.s b.ds b.t b.r b.e b.dr b.de b.s0 b.r0 b.e0 b.dr0 b.de0) := rfl
@[simp] lemma Bounds.b_eq_apply_nat (b : Bounds) (k : ℕ) (kn : k < b.n) : b[k] = b k := by
  simp only [b.b_eq, getElem_def, apply_eq]
@[simp] lemma Bounds.b_eq_apply_fin (b : Bounds) (k : Fin b.n) : b[k] = b k := by
  simp only [Fin.getElem_fin, getElem_def, apply_eq, b.b_eq k]

/-- Fast computation of iteration bounds -/
def bounds (p : ℕ) (s ds : ℤ) (t r e dr de : Dyadic) (s0 : 0 ≤ s) (t0 : 0 ≤ t) (r0 : 0 ≤ r)
    (e0 : 0 ≤ e) (dr0 : 0 ≤ dr) (de0 : 0 ≤ de) (n : ℕ) :
    Bounds where
  p := p
  s := s
  ds := ds
  n := n
  t := t
  r := r
  e := e
  dr := dr
  de := de
  b := Vector.iterate (Bound.step p s r r0) (Bound.start s ds t r e dr de s0 r0 e0 dr0 de0) n
  s0 := s0
  t0 := t0
  r0 := r0
  e0 := e0
  dr0 := dr0
  de0 := de0
  b_eq := by simp

/-- Exact radius, needed for `Disc` types -/
noncomputable def Bounds.r' (b : Bounds) : ℕ → ℝ
  | 0 => b.r
  | k + 1 => (b k).th / 2 ^ (2 * b.s) + b.r + (√2)⁻¹ / 2 ^ b.s

/-- Exact radius, needed for `Disc` types -/
noncomputable def Bounds.e' (b : Bounds) : ℕ → ℝ
  | 0 => b.e
  | k + 1 => 2 * (√(b k).th / 2 ^ b.s) * b.e' k + b.e' k ^ 2 + 0 + (√2)⁻¹ / 2 ^ b.s

/-- Exact radius, needed for `Disc` types -/
noncomputable def Bounds.dr' (b : Bounds) : ℕ → ℝ
  | 0 => b.dr
  | k + 1 => 2 * (√(b k).th / 2 ^ b.s) * b.dr' k + 1

/-- Exact radius, needed for `Disc` types -/
noncomputable def Bounds.de' (b : Bounds) : ℕ → ℝ
  | 0 => b.de
  | k + 1 => 2 * (√(b k).th / 2 ^ b.s) * b.de' k + b.dr' k * (2 * b.e' k) + 2 * b.e' k * b.de' k + 0

/-- The squared error bound is the same as the square error bound -/
noncomputable def Bounds.e2' (b : Bounds) (k : ℕ) : ℝ :=
  2 * b.r' k * b.e' k + b.e' k ^ 2

-- Our iterated bounds are nonnegative
@[bound] lemma Bounds.r'_nonneg (b : Bounds) (k : ℕ) : 0 ≤ b.r' k := by
  induction' k <;> simp only [Bounds.r'] <;> bound
@[bound] lemma Bounds.e'_nonneg (b : Bounds) (k : ℕ) : 0 ≤ b.e' k := by
  induction' k <;> simp only [Bounds.e'] <;> bound
@[bound] lemma Bounds.dr'_nonneg (b : Bounds) (k : ℕ) : 0 ≤ b.dr' k := by
  induction' k <;> simp only [Bounds.dr'] <;> bound
@[bound] lemma Bounds.de'_nonneg (b : Bounds) (k : ℕ) : 0 ≤ b.de' k := by
  induction' k <;> simp only [Bounds.de'] <;> bound
@[bound] lemma Bounds.e2'_nonneg (b : Bounds) (k : ℕ) : 0 ≤ b.e2' k := by
  simp only [Bounds.e2']; bound

@[bound] lemma Bounds.le_r_nat (b : Bounds) (k : ℕ) : b.r' k ≤ (b k).r := by
  induction' k with k h
  · simp [Bounds.apply_eq, r', Bound.start]
  · simp only [r', apply_eq, Function.iterate_succ_apply', Bound.step, add_zero]
    refine Dyadic.le_roundUp_of_le ?_
    simp [div_pow, ← zpow_two_mul, ← Dyadic.toReal_def]
    bound

@[bound] lemma Bounds.le_e_nat (b : Bounds) (k : ℕ) : b.e' k ≤ (b k).e := by
  induction' k with k h
  · simp [Bounds.apply_eq, e', Bound.start]
  · have le_r := b.le_r_nat k
    simp only [e', apply_eq, Function.iterate_succ_apply', Bound.step, add_zero] at le_r ⊢
    exact Dyadic.le_roundUp_of_le (by simp [← Dyadic.toReal_def]; bound)

@[bound] lemma Bounds.le_dr_nat (b : Bounds) (k : ℕ) : b.dr' k ≤ (b k).dr := by
  induction' k with k h
  · simp [Bounds.apply_eq, dr', Bound.start]
  · simp only [dr', apply_eq, Function.iterate_succ_apply', Bound.step, add_zero]
    refine Dyadic.le_roundUp_of_le ?_
    simp [← Dyadic.toReal_def]
    bound

@[bound] lemma Bounds.le_de_nat (b : Bounds) (k : ℕ) : b.de' k ≤ (b k).de := by
  induction' k with k h
  · simp [Bounds.apply_eq, de', Bound.start]
  · have le_dr := b.le_dr_nat k
    have le_e := b.le_e_nat k
    simp only [de', apply_eq, Function.iterate_succ_apply', Bound.step, add_zero] at le_dr le_e ⊢
    refine Dyadic.le_roundUp_of_le ?_
    simp [← Dyadic.toReal_def]
    bound

@[bound] lemma Bounds.le_r (b : Bounds) (k : ℕ) (kn : k < b.n) : b.r' k ≤ b[k].r := by
  simp only [b_eq_apply_nat]; bound
@[bound] lemma Bounds.le_e (b : Bounds) (k : ℕ) (kn : k < b.n) : b.e' k ≤ b[k].e := by
  simp only [b_eq_apply_nat]; bound
@[bound] lemma Bounds.le_dr (b : Bounds) (k : ℕ) (kn : k < b.n) : b.dr' k ≤ b[k].dr := by
  simp only [b_eq_apply_nat]; bound
@[bound] lemma Bounds.le_de (b : Bounds) (k : ℕ) (kn : k < b.n) : b.de' k ≤ b[k].de := by
  simp only [b_eq_apply_nat]; bound

/-!
### Mandelbrot iteration of `Disc`
-/

/-- The result of `Disc` iteration -/
inductive Bounds.Iter (b : Bounds) where
  /-- We hit the iteration limit. Return steps taken and final (unescaped) iterate. -/
  | limit : (z : Disc b.s (b.r' b.n) (b.e' b.n)) → b.Iter
  /-- We escaped the desired radius. Return steps taken, final (escaped) iterate `z`, `z.sqr`, and
      the squared norm of `z`. -/
  | escape : (k : ℕ) → k < b.n → (z : Disc b.s (b.r' k) (b.e' k)) →
      (z2 : Disc (2 * b.s) (b.r' k ^ 2) (b.e2' k)) →
      (zq : NormSq (2 * b.s) (b.r' k ^ 2) (b.e2' k)) →
      z2 = z.sqr → zq = z.normSq → b.Iter

/-- Inner iteration loop -/
def Bounds.iterate' (b : Bounds) (c : Disc (2 * b.s) b.r 0) (k : ℕ)
    (z : Disc b.s (b.r' k) (b.e' k)) (dz : Disc b.ds (b.dr' k) (b.de' k)) :
      (i : ℕ) → k + i = b.n → b.Iter
  | 0, _ =>
    have kn : k = b.n := by omega
    .limit (z.cast (by rw [kn]) (by rw [kn]))
  | i + 1, _ =>
    let zn := z.normSq
    if h : b[k].th < zn.a then .escape k (by omega) z z.sqr zn rfl rfl else
    have le : ‖z.val‖ ≤ √b[k].th / 2 ^ b.s := by simpa [zn, z.a_normSq_le_iff_norm_le] using h
    let zs := z.small le
    let w := (zs.sqr + c).lower b.s (by have := b.s0; omega)
    let dw := zs.twice * dz --+ Disc.one _ _
    have re : (√↑b[k].th / 2 ^ b.s) ^ 2 + b.r + (√2)⁻¹ / 2 ^ b.s = b.r' (k + 1) := by
      simp only [b_eq_apply_nat, r', div_pow, ← zpow_two_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
    b.iterate' c (k + 1) (w.cast re (by simp [Bounds.e'])) (dw.cast (by sorry) (by sorry)) i (by omega)

/-- Iterate until we escape a given radius, as measured by `t = thresholds ...` -/
def Bounds.iterate (b : Bounds) (c : Disc (2 * b.s) b.r 0) (z : Disc b.s b.r b.e) : b.Iter :=
  b.iterate' c 0 z 1 b.n (by omega)
