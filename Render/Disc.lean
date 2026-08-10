import Interval.Approx.Approx
import Mathlib.Analysis.Complex.Basic
import Render.Dyadic
import Render.Int

/-!
## `ℕ`-based fixpoint complex arithmetic for Mandelbrot iteration purposes

These classes are very hard to use, but are designed to compile down to plain fixed-precision
integer arithmetic that tracks error bounds entirely implicitly.

We use a lot of dependent typing so that lemmas are clean. In particular, `Disc` includes the
radius bound, so we need to prove radius bounds for results as we define operations.

We perform fixpoint operations in two phases:

1. Lossless expansion operations, which are exact on `val` but increase required precision.
2. Lossy rounding operations (`lower`), we decrease precision and slightly increase error.
-/

open Metric (ball)

/-!
### Types and approximation semantics
-/

/-- Bounds on a disc -/
structure Bound where
  /-- Bound precision, when we need to make dyadic approximations -/
  p : ℕ
  /-- Precision of the `Disc` -/
  s : ℤ
  /-- Radius bound -/
  r : Dyadic
  /-- Error bound -/
  e : Dyadic
  /-- Radius is nonnegative -/
  r0 : 0 ≤ r
  /-- Error is nonnegative -/
  e0 : 0 ≤ e
  deriving Repr

/-- An approximate complex number near `⟨re,im⟩ / 2 ^ s`, with magnitude `≤ r` and error `≤ e` -/
structure Disc (b : Bound) where
  re : ℤ
  im : ℤ
  normSq_le' : re ^ 2 + im ^ 2 ≤ (b.r : ℝ) ^ 2 * 2 ^ (2 * b.s)
  deriving Repr

/-- Squared norm approximation from a disc -/
structure NormSq (b : Bound) where
  a : ℕ
  sq_le' : a ≤ (b.r : ℝ) * 2 ^ b.s
  deriving Repr

variable {b b0 b1 : Bound} {q' : ℝ} {z' w' z0' z1' : ℂ}

/-- The center of our approximating box -/
noncomputable def Disc.val (z : Disc b) : ℂ := ⟨z.re, z.im⟩ / 2 ^ b.s

/-- The central squared norm estimate -/
noncomputable def NormSq.val (q : NormSq b) : ℝ := q.a / 2 ^ b.s

instance Disc.instApprox : Approx (Disc b) ℂ where
  approx z z' := ‖z.val - z'‖ ≤ b.e

instance NormSq.instApprox : Approx (NormSq b) ℝ where
  approx q q' := ‖q.val - q'‖ ≤ b.e

/-!
### Basic properties and operation definitions
-/

attribute [bound] Bound.r0 Bound.e0

/-- `normSq_le'` in terms of scaled, unsquared norm -/
lemma Disc.normSq_le'_iff_norm_le' {x y : ℤ} {s : ℤ} {r : Dyadic} (r0 : 0 ≤ r := by bound) :
    x ^ 2 + y ^ 2 ≤ (r : ℝ) ^ 2 * 2 ^ (2 * s) ↔ ‖(⟨x, y⟩ : ℂ)‖ ≤ r * 2 ^ s := by
  rw [mul_comm (2 : ℤ), zpow_mul (2 : ℝ), zpow_two_eq_pow, ← mul_pow, ← Complex.normSq_add_mul_I,
    ← Complex.sq_norm, sq_le_sq₀ (by bound) (by bound), Complex.mk_eq_add_mul_I]

/-- Scaled norm bound in terms of unscaled norm bound -/
lemma Disc.norm_le'_iff_norm_le {x y : ℤ} {r : ℝ} {s : ℤ} :
    ‖(⟨x, y⟩ : ℂ)‖ ≤ r * 2 ^ s ↔ ‖(⟨x, y⟩ : ℂ) / 2 ^ s‖ ≤ r := by
  simp [div_le_iff₀]

/-- Scaled norm bound -/
@[bound] lemma Disc.norm_le' (z : Disc b) : ‖(⟨z.re, z.im⟩ : ℂ)‖ ≤ b.r * 2 ^ b.s :=
  (normSq_le'_iff_norm_le' b.r0).mp z.normSq_le'

/-- Unscaled norm bound -/
@[bound] lemma Disc.norm_le (z : Disc b) : ‖z.val‖ ≤ b.r :=
  norm_le'_iff_norm_le.mp z.norm_le'

lemma Disc.approx_def {z : Disc b} : approx z z' ↔ ‖z.val - z'‖ ≤ b.e := by rfl
lemma NormSq.approx_def {q : NormSq b} : approx q q' ↔ ‖q.val - q'‖ ≤ b.e := by rfl

-- Zero
def Disc.zero : Disc b := ⟨0, 0, by simp; bound⟩
instance Disc.instZero : Zero (Disc b) := ⟨.zero⟩
@[simp] lemma Disc.re_zero : (0 : Disc b).re = 0 := rfl
@[simp] lemma Disc.im_zero : (0 : Disc b).im = 0 := rfl

-- One
-- DO NOT SUBMIT: Change to add_one
/-
def Disc.one (s : ℤ) (s0 : 0 ≤ s) : Disc s 1 0 := ⟨1 <<< s.toNat, 0, zero_le_one, by rfl, by
  simp [Int.shiftLeft_eq, ← pow_mul, mul_comm]; nth_rw 2 [← Int.toNat_of_nonneg s0]; norm_cast⟩
@[simp] lemma Disc.re_one (s0 : 0 ≤ s) : (one s s0).re = 1 <<< s := by
  simp only [one, Int.natCast_shiftLeft, Nat.cast_one]
  nth_rw 2 [← Int.toNat_of_nonneg s0]
  rw [Int.shiftLeft_natCast_right]
@[simp] lemma Disc.im_one (s0 : 0 ≤ s) : (one s s0).im = 0 := rfl
-/

def Bound.sqr (b : Bound) : Bound where
  p := b.p
  s := 2 * b.s
  r := b.r ^ 2
  e := (2 * b.r + b.e) * b.e
  r0 := by bound
  e0 := by refine mul_nonneg (add_nonneg (by bound) b.e0) b.e0

def Disc.sqr (z : Disc b) : Disc b.sqr :=
  let r2 := z.re * z.re
  let i2 := z.im * z.im
  let c := z.re * z.im
  { re := r2 - i2
    im := c <<< 1
    normSq_le' := by
      have e : (r2 * i2 : ℝ) = c ^ 2 := by simp [r2, i2, c]; ring
      refine le_trans (b := ((r2 + i2) ^ 2 : ℝ)) (le_of_eq ?_) ?_
      · simp [mul_pow, ← e]
        ring_nf
      · simp only [Bound.sqr, Dyadic.toReal_pow]
        rw [mul_comm 2, zpow_mul, zpow_two_eq_pow, ← mul_pow]
        simp only [r2, i2, ← pow_two, Int.cast_pow]
        bound [z.normSq_le'] }

def Disc.normSq (z : Disc b) : NormSq b.sqr where
  a := (z.re * z.re + z.im * z.im).toNat
  sq_le' := by
    refine le_trans ?_ (le_trans z.normSq_le' (le_of_eq ?_))
    · norm_cast
      rw [← pow_two, ← pow_two, ← Int.eq_natCast_toNat.mpr (by bound)]
    · simp [Bound.sqr]

def Bound.add (b0 b1 : Bound) : Bound where
  p := max b0.p b1.p
  s := max b0.s b1.s
  r := b0.r + b1.r
  e := b0.e + b1.e
  r0 := add_nonneg b0.r0 b1.r0
  e0 := add_nonneg b0.e0 b1.e0

instance : Add Bound := ⟨Bound.add⟩
lemma Bound.add_def : b0 + b1 = add b0 b1 := rfl

def Disc.add (z0 : Disc b0) (z1 : Disc b1) : Disc (b0 + b1) :=
  let d := if b0.s ≤ b1.s then ((b1.s - b0.s).toNat, 0) else (0, (b0.s - b1.s).toNat)
  { re := z0.re <<< d.1 + z1.re <<< d.2
    im := z0.im <<< d.1 + z1.im <<< d.2
    normSq_le' := by
      rw [normSq_le'_iff_norm_le']
      simp only [Int.shiftLeft_eq, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
        Bound.add_def, Bound.add, Dyadic.toReal_add, add_mul]
      by_cases le : b0.s ≤ b1.s
      · simp? [d, le]
        have le0 := mul_le_mul_of_nonneg_right z0.norm_le' (a := 2 ^ (b1.s - b0.s).toNat) (by bound)
        refine le_trans (le_trans (le_of_eq ?_) (norm_add_le _ _)) (add_le_add le0 z1.norm_le')
      have e0 : max b0.s b1.s = b0.s + d.1 := by split_ifs at d <;> omega
      simp? [Int.shiftLeft_eq]
    }
/-
  re := z0.re + z1.re
  im := z0.im + z1.im
  normSq_le' := by
    rw [normSq_le'_iff_norm_le', add_mul]
    refine le_trans (le_trans (le_of_eq ?_) (norm_add_le _ _)) (add_le_add z0.norm_le' z1.norm_le')
    simp [Complex.mk_eq_add_mul_I]
    ring_nf
    -/

/-- `HAdd` instance to access `add` -/
instance Disc.instHAdd : HAdd (Disc s r0 e0) (Disc s r1 e1) (Disc s (r0 + r1) (e0 + e1)) where
  hAdd z0 z1 := add z0 z1

lemma Disc.add_def {z0 : Disc s r0 e0} {z1 : Disc s r1 e1} : z0 + z1 = add z0 z1 := rfl

/-- Lossless multiplication, with tight result bounds -/
def Disc.mul (z0 : Disc s0 r0 e0) (z1 : Disc s1 r1 e1) : Disc (s0 + s1) (r0 * r1)
    (r0 * e1 + r1 * e0 + e0 * e1) where
  re := z0.re * z1.re - z0.im * z1.im
  im := z0.re * z1.im + z0.im * z1.re
  r0 := by bound
  e0 := by bound
  normSq_le' := by
    have h := mul_le_mul z0.normSq_le' z1.normSq_le' (by bound) (by bound)
    refine le_trans (le_of_eq (by norm_cast; ring)) (le_trans h (le_of_eq ?_))
    simp [zpow_two_mul, zpow_add₀]
    ring

/-- `HMul` instance to access `mul` -/
instance Disc.instHMul : HMul (Disc s0 r0 e0) (Disc s1 r1 e1)
    (Disc (s0 + s1) (r0 * r1) (r0 * e1 + r1 * e0 + e0 * e1)) where
  hMul z0 z1 := mul z0 z1

lemma Disc.mul_def {z0 : Disc s0 r0 e0} {z1 : Disc s1 r1 e1} : z0 * z1 = mul z0 z1 := rfl

/-- Lower precision to `t` bits, rounding to nearest -/
def Disc.lower (z : Disc s r e) (t : ℤ) (ts : t ≤ s) :
    Disc t (r + (√2)⁻¹ / 2 ^ t) (e + (√2)⁻¹ / 2 ^ t) :=
  let d := (s - t).toNat
  { re := z.re.shiftRightNear d
    im := z.im.shiftRightNear d
    r0 := by bound
    e0 := by bound
    normSq_le' := by
      rw [normSq_le'_iff_norm_le', add_mul, div_mul_cancel₀ _ (by positivity)]
      trans ‖(⟨z.re, z.im⟩ : ℂ) / 2 ^ d +
        (⟨z.re.shiftRightNear d, z.im.shiftRightNear d⟩ - ⟨z.re, z.im⟩ / 2 ^ d)‖
      · simp [Complex.mk_eq_add_mul_I]
      · refine le_trans (norm_add_le _ _) ?_
        simp only [Complex.norm_div, norm_pow, Complex.norm_ofNat]
        grw [z.norm_le']
        have st : s - d = t := by omega
        rw [mul_div_assoc, ← zpow_natCast, ← zpow_sub₀ (by norm_num)]
        bound }

/-- Learn that we're small -/
def Disc.small (z : Disc s r e) {t : ℝ} (le : ‖z.val‖ ≤ t) : Disc s t e where
  re := z.re
  im := z.im
  r0 := le_trans (norm_nonneg _) le
  e0 := z.e0
  normSq_le' := by
    have t0 : 0 ≤ t := le_trans (norm_nonneg _) le
    rw [normSq_le'_iff_norm_le' t0, norm_le'_iff_norm_le]
    exact le

/-- Don't change `r` and `e` -/
def Disc.cast (z : Disc s r0 e0) (rr : r0 = r1) (ee : e0 = e1) : Disc s r1 e1 where
  re := z.re
  im := z.im
  r0 := rr ▸ z.r0
  e0 := ee ▸ z.e0
  normSq_le' := by simpa only [rr] using z.normSq_le'

/-- Shift left -/
def Disc.shiftLeft (z : Disc s r e) (n : ℤ) :
    Disc (s - n) (r * 2 ^ n) (e * 2 ^ n) where
  re := z.re
  im := z.im
  r0 := by bound
  e0 := by bound
  normSq_le' := by
    refine le_trans z.normSq_le' (le_of_eq ?_)
    rw [mul_pow, zpow_two_mul, mul_sub, zpow_sub₀ (by norm_num)]
    simp only [zpow_two_mul]
    field_simp

/-- Multiply by two -/
def Disc.twice (z : Disc s r e) : Disc (s - 1) (2 * r) (2 * e) :=
  (z.shiftLeft 1).cast (by ring) (by ring)

/-!
### Our arithmetic operations are conservative
-/

@[simp] lemma Disc.val_zero : (0 : Disc s 0 0).val = 0 := by simp [val, Complex.ext_iff]

@[approx, simp] lemma Disc.approx_zero : approx (0 : Disc s 0 0) (0 : ℂ) := by
  simp only [approx_def, val_zero, sub_self, norm_zero, le_refl]

@[simp] lemma Disc.val_one {s0 : 0 ≤ s} : (one s s0).val = 1 := by
  have e : ((1 <<< s : ℤ) : ℝ) = 2 ^ s := by
    rw [← Int.toNat_of_nonneg s0, zpow_natCast]
    simp only [Int.shiftLeft_natCast_right, Int.shiftLeft_eq, one_mul, Int.cast_pow, Int.cast_ofNat]
  simp [val, Complex.mk_eq_add_mul_I, e, zpow_ne_zero]

@[approx, simp] lemma Disc.approx_one {s0 : 0 ≤ s} : approx (one s s0) (1 : ℂ) := by
  simp only [approx_def, val_one, sub_self, norm_zero, le_refl]

/-- Addition has exact center -/
@[simp] lemma Disc.val_add {z0 : Disc s r0 e0} {z1 : Disc s r1 e1} :
    (z0 + z1).val = z0.val + z1.val := by
  simp [val, add_def, Complex.mk_eq_add_mul_I, add]
  ring

/--- Addition is conservative -/
@[approx] lemma Disc.approx_add {z0 : Disc s r0 e0} {z1 : Disc s r1 e1} {z0' : ℂ} {z1' : ℂ}
    (a0 : approx z0 z0') (a1 : approx z1 z1') : approx (z0 + z1) (z0' + z1') := by
  simp only [approx_def, val_add] at a0 a1 ⊢
  refine le_trans (le_trans (le_of_eq ?_) (norm_add_le _ _)) (add_le_add a0 a1)
  ring_nf

/-- Multiply has exact center -/
@[simp] lemma Disc.val_mul {z0 : Disc s0 r0 e0} {z1 : Disc s1 r1 e1} :
    (z0 * z1).val = z0.val * z1.val := by
  have t0 : (2 : ℂ) ≠ 0 := by norm_num
  simp [val, mul_def, Complex.mk_eq_add_mul_I, zpow_add₀ t0, mul]
  ring_nf
  simp only [Complex.I_sq]
  ring_nf

/--- Multiply is conservative -/
@[approx] lemma Disc.approx_mul {z0 : Disc s0 r0 e0} {z1 : Disc s1 r1 e1} {z0' : ℂ} {z1' : ℂ}
    (a0 : approx z0 z0') (a1 : approx z1 z1') : approx (z0 * z1) (z0' * z1') := by
  simp only [approx_def, val_mul] at a0 a1 ⊢
  generalize hd0 : z0.val - z0' = d0 at a0
  generalize hd1 : z1.val - z1' = d1 at a1
  calc ‖z0.val * z1.val - z0' * z1'‖
    _ = ‖z0.val * d1 + z1.val * d0 - d0 * d1‖ := by simp only [← hd0, ← hd1]; ring_nf
    _ ≤ ‖z0.val * d1 + z1.val * d0‖ + ‖d0 * d1‖ := by bound
    _ ≤ ‖z0.val * d1‖ + ‖z1.val * d0‖ + ‖d0 * d1‖ := by bound
    _ ≤ _ := by simp only [norm_mul]; bound

/--- Squaring has exact center -/
@[simp] lemma Disc.val_sqr (z : Disc s r e) : z.sqr.val = z.val ^ 2 := by
  simp [val, Complex.mk_eq_add_mul_I, sqr, div_pow, ← zpow_two_mul]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The analytic reason `sqr` is conservative -/
lemma Disc.norm_sq_sub_sq (z w : ℂ) : ‖z ^ 2 - w ^ 2‖ ≤ ‖z - w‖ * (‖z‖ + ‖w‖) := by
  simp only [sq_sub_sq, Complex.norm_mul, mul_comm ‖z + w‖]
  bound

/--- Squaring is conservative -/
@[approx] lemma Disc.approx_sqr {z : Disc s r e} (a : approx z z') : approx z.sqr (z' ^ 2) := by
  simp only [approx_def, val_sqr] at a ⊢
  refine le_trans (norm_sq_sub_sq _ _) ?_
  have zn : ‖z'‖ ≤ r + e := by
    calc ‖z'‖
      _ = ‖z.val - (z.val - z')‖ := by ring_nf
      _ ≤ ‖z.val‖ + ‖z.val - z'‖ := by bound
      _ ≤ _ := by bound
  exact le_trans (b := e * (r + (r + e))) (by bound) (le_of_eq (by ring))

/-- Squared norm has exact center -/
@[simp] lemma Disc.val_normSq (z : Disc s r e) : z.normSq.val = ‖z.val‖ ^ 2 := by
  simp only [NormSq.val, normSq, ← pow_two, val, Complex.norm_div, Complex.norm_ofNat, div_pow,
    Complex.sq_norm, Complex.normSq_mk, zpow_two_mul, norm_zpow]
  rw [div_left_inj' (by positivity)]
  norm_cast
  rw [← Int.eq_natCast_toNat.mpr (by bound)]

/-- Squared norm is conservative -/
@[approx] lemma Disc.approx_normSq {z : Disc s r e} (a : approx z z') :
    approx z.normSq (‖z'‖ ^ 2) := by
  simp only [approx_def, NormSq.approx_def, val_normSq, sq_sub_sq, norm_mul,
    Real.norm_eq_abs] at a ⊢
  calc |‖z.val‖ + ‖z'‖| * |‖z.val‖ - ‖z'‖|
    _ = (‖z.val‖ + ‖z.val - (z.val - z')‖) * |‖z.val‖ - ‖z'‖| := by
      rw [abs_of_nonneg (by bound)]; ring_nf
    _ ≤ (r + (‖z.val‖ + ‖z.val - z'‖)) * ‖z.val - z'‖ := by bound
    _ ≤ (r + (r + e)) * e := by bound
    _ = 2 * r * e + e ^ 2 := by ring

-- `sqr_and_normSq` inherits the properties of `sqr` and `normSq`
@[simp] lemma Disc.fst_sqr_and_normSq (z : Disc s r e) : z.sqr_and_normSq.1 = z.sqr := rfl
@[simp] lemma Disc.snd_sqr_and_normSq (z : Disc s r e) : z.sqr_and_normSq.2 = z.normSq := rfl
@[approx] lemma Disc.approx_fst_sqr_and_normSq {z : Disc s r e} (a : approx z z') :
    approx z.sqr_and_normSq.1 (z' ^ 2) := by
  rw [fst_sqr_and_normSq]
  approx
@[approx] lemma Disc.approx_snd_sqr_and_normSq {z : Disc s r e} (a : approx z z') :
    approx z.sqr_and_normSq.2 (‖z'‖ ^ 2) := by
  rw [snd_sqr_and_normSq]
  approx

/-- Precision loss is conservative -/
@[approx] lemma Disc.approx_lower {z : Disc s r e} (a : approx z z') {t : ℤ} (ts : t ≤ s) :
    approx (z.lower t ts) z' := by
  have de : ∀ z : ℂ, z / 2 ^ t - z' = (z - z' * 2 ^ t) / 2 ^ t := by
    intro z
    rw [sub_div, mul_div_assoc, div_self (by simp [zpow_ne_zero]), mul_one]
  simp only [approx_def, val, lower, de, Complex.norm_div, norm_zpow, Complex.norm_ofNat]
  rw [div_le_iff₀ (by bound), add_mul, div_mul_cancel₀ _ (by positivity)]
  trans ‖(z.val - z') * 2 ^ t +
    ((⟨z.re.shiftRightNear (s - t).toNat, z.im.shiftRightNear (s - t).toNat⟩ : ℂ) - z.val * 2 ^ t)‖
  · simp [Complex.mk_eq_add_mul_I]
    exact le_of_eq (by ring_nf)
  · refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
    · simp
      bound [z.norm_le]
    · rw [val, div_mul, ← zpow_sub₀ (by norm_num), ← Int.toNat_of_nonneg (a := s - t) (by omega),
        zpow_natCast]
      bound

/-- `.small` doesn't change val -/
@[simp] lemma Disc.val_small {z : Disc s r e} {t : ℝ} {le : ‖z.val‖ ≤ t} :
    (z.small le).val = z.val := rfl

/-- `.small` is conservative -/
@[approx] lemma Disc.approx_small {z : Disc s r e} {t : ℝ} {le : ‖z.val‖ ≤ t} (a : approx z z') :
    approx (z.small le) z' := by
  simpa only [approx_def, val_small] using a

/-- Wrte a `z.normSq.a` bound in terms of `z.val` -/
lemma Disc.a_normSq_le_iff_normSq_le (z : Disc s r e) (th : ℕ) :
    z.normSq.a ≤ th ↔ ‖z.val‖ ^ 2 ≤ th / 2 ^ (2 * s) := by
  rw [← z.val_normSq, NormSq.val, div_le_div_iff_of_pos_right (by positivity), Nat.cast_le]

/-- Wrte a `z.normSq.a` bound in terms of `z.val` -/
lemma Disc.a_normSq_le_iff_norm_le (z : Disc s r e) (th : ℕ) :
    z.normSq.a ≤ th ↔ ‖z.val‖ ≤ √th / 2 ^ s := by
  rw [z.a_normSq_le_iff_normSq_le, ← sq_le_sq₀ (norm_nonneg _) (by bound), div_pow,
    Real.sq_sqrt (by bound), ← zpow_two_mul, mul_comm _ s]

/-- `cast` doesn't change `val` -/
@[simp] lemma Disc.val_cast (z : Disc s r0 e0) (rr : r0 = r1) (ee : e0 = e1) :
    (z.cast rr ee).val = z.val := rfl

/-- `cast` is conservative -/
@[approx] lemma Disc.approx_cast {z : Disc s r0 e0} {rr : r0 = r1} {ee : e0 = e1}
    (a : approx z z') :
    approx (z.cast rr ee) z' := by simpa only [approx_def, val_cast, ee] using a

/-- `cast` is conservative -/
@[simp] lemma Disc.approx_cast_iff {z : Disc s r0 e0} {rr : r0 = r1} {ee : e0 = e1} :
    approx (z.cast rr ee) z' ↔ approx z z' := by simp only [approx_def, val_cast, ee]

/-- `shiftLeft` has exact center -/
@[simp] lemma Disc.val_shiftLeft {z : Disc s r e} {n : ℤ} :
    (z.shiftLeft n).val = z.val * 2 ^ n := by
  have e : ∀ n : ℤ, (2 : ℂ) ^ n = (2 ^ n : ℝ) := by simp
  have t0 : (2 : ℝ) ≠ 0 := by norm_num
  simp only [val, shiftLeft, Complex.ext_iff, Complex.div_re, Complex.mul_re, Complex.mul_im, e,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_div, add_zero, zero_add, Complex.div_im,
    sub_zero, ← Complex.sq_norm, Complex.norm_real, Real.norm_eq_abs, sq_abs, zpow_sub₀ t0]
  field_simp
  simp only [and_self]

/-- `shiftLeft` is conservative -/
@[approx] lemma Disc.approx_shiftLeft {z : Disc s r e} {n : ℤ} (a : approx z z') :
    approx (z.shiftLeft n) (z' * 2 ^ n) := by
  simp only [approx_def, val_shiftLeft, ← sub_mul, norm_mul, norm_zpow, Complex.norm_ofNat] at a ⊢
  bound

/-- `twice` has exact center -/
@[simp] lemma Disc.val_twice {z : Disc s r e} : z.twice.val = 2 * z.val := by
  simp only [twice, val_cast, val_shiftLeft, zpow_one, mul_comm]

/-- `shiftLeft` is conservative -/
@[approx] lemma Disc.approx_twice {z : Disc s r e} (a : approx z z') :
    approx z.twice (2 * z') := by
  simpa only [twice, mul_comm, approx_cast_iff, zpow_one] using approx_shiftLeft (n := 1) a

/-!
### Machinery to fit in particular numbers of signed-integer bits
-/

/-- Whether precision `s`, radius `r` fits in `b``signed bits -/
def Disc.fits (s : ℤ) (r : Dyadic) (b : ℕ) : Bool :=
  r <<< s ≤ (1 : Dyadic) <<< (b - 1) - 1

lemma Disc.fits_mono {r : Dyadic} {b : ℕ} (r0 : 0 ≤ r) {s0 s1 : ℤ} (le : s0 ≤ s1)
    (f : fits s1 r b) : fits s0 r b := by
  simp only [fits, decide_eq_true_eq] at f ⊢
  refine le_trans ?_ f
  simp only [← Dyadic.toReal_le, Dyadic.toReal_shiftLeftInt]
  bound

/-- A particular small `s` fits. This might not be the best one. -/
lemma Disc.exist_fits' {r : Dyadic} {b : ℕ} (r0 : 0 ≤ r) (b2 : 2 ≤ b) :
    fits (b - 2 - r.log2Up) r b := by
  have h := Dyadic.le_log2Up r0
  simp only [← Dyadic.toReal_le, Dyadic.toReal_shiftLeftInt, Dyadic.toReal_one, one_mul, fits,
    Dyadic.toReal_sub, Dyadic.toReal_shiftLeftNat, decide_eq_true_eq] at h ⊢
  trans 2 ^ (b - 2 : ℤ)
  · rw [zpow_sub₀ (by norm_num)]
    field_simp
    exact h
  · have e : (b : ℤ) - 2 = (b - 1 : ℕ) - 1 := by omega
    rw [e, zpow_sub₀ (by norm_num), zpow_one, div_le_iff₀ (by norm_num), zpow_natCast, sub_mul,
      le_sub_iff_add_le, one_mul, mul_two]
    bound

/-- Any sufficiently small `s` fits -/
lemma Disc.exist_fits (s : ℤ) {r : Dyadic} {b : ℕ} (r0 : 0 ≤ r) (b2 : 2 ≤ b) :
    ∃ n : ℕ, fits (s - n) r b :=
  ⟨(s - (b - 2 - r.log2Up)).toNat, fits_mono r0 (by omega) (exist_fits' r0 b2)⟩

/-- The maximum precision `s` that can represent a given radius `r`, using `b` signed bits -/
def Disc.s_of_r (r : Dyadic) (b : ℕ) (r0 : 0 ≤ r) (b2 : 2 ≤ b) : ℤ :=
  let s := b - r.log2Up  -- Guess too high, and let `Nat.find` decrease a bit
  s - Nat.find (exist_fits s r0 b2)

/-- `s_of_r` fits in `b` signed bits -/
lemma Disc.fits_s_of_r (r : Dyadic) (b : ℕ) (r0 : 0 ≤ r) (b2 : 2 ≤ b) :
    fits (s_of_r r b r0 b2) r b :=
  Nat.find_spec (exist_fits _ r0 b2)

-- Unit test that `s_of_r` is optimal
private lemma s_of_r_0 : Disc.s_of_r (2 ^ 63 - 1) 64 (by norm_num) (by norm_num) = 0 := by decide
private lemma s_of_r_1 : Disc.s_of_r (2 ^ 63) 64 (by norm_num) (by norm_num) = -1 := by decide
private lemma s_of_r_2 : Disc.s_of_r (2 ^ 62 - 1) 64 (by norm_num) (by norm_num) = 1 := by decide
