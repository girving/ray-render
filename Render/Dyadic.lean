import Interval.Approx.Dyadic
import Interval.Misc.Decimal
import Mathlib.Data.Nat.Size
import Mathlib.Data.Real.Sqrt

/-!
## Dyadic facts
-/

open scoped Real

attribute [bound] Dyadic.le_roundUp Int.cast_nonneg
@[bound] public alias ⟨_, Bound.rat_cast_le⟩ := Rat.cast_le

-- `norm_num` doesn't handle `Dyadic`, alas
@[bound] lemma Dyadic.two_pos : 0 < (2 : Dyadic) := by decide
@[bound] lemma Dyadic.two_nonneg : 0 ≤ (2 : Dyadic) := by decide
@[bound] lemma Dyadic.three_pos : 0 < (3 : Dyadic) := by decide
@[bound] lemma Dyadic.three_nonneg : 0 ≤ (3 : Dyadic) := by decide
@[bound] lemma Dyadic.four_pos : 0 < (4 : Dyadic) := by decide
@[bound] lemma Dyadic.four_nonneg : 0 ≤ (4 : Dyadic) := by decide

/-- Coersion from `Dyadic` to `ℝ` -/
@[coe] def Dyadic.toReal (x : Dyadic) : ℝ := x.toRat
instance Dyadic.instCoeReal : CoeTail Dyadic ℝ where coe x := x.toReal
lemma Dyadic.toReal_def (x : Dyadic) : x.toReal = x.toRat := rfl

-- `simp` doesn't handle `Dyadic`, alas
@[simp] lemma Dyadic.toRat_two : toRat 2 = 2 := by decide
@[simp] lemma Dyadic.toRat_three : toRat 3 = 3 := by decide
@[simp] lemma Dyadic.toRat_four : toRat 4 = 4 := by decide
@[simp] lemma Dyadic.toReal_two : ((2 : Dyadic) : ℝ) = 2 := by simp [toReal_def]
@[simp] lemma Dyadic.toReal_three : ((3 : Dyadic) : ℝ) = 3 := by simp [toReal_def]
@[simp] lemma Dyadic.toReal_four : ((4 : Dyadic) : ℝ) = 4 := by simp [toReal_def]

@[bound] lemma Dyadic.toReal_nonneg {x : Dyadic} (x0 : 0 ≤ x) : 0 ≤ (x : ℝ) := by
  simpa [toReal_def]

@[simp] lemma Dyadic.toReal_neg (x : Dyadic) : ((-x : Dyadic) : ℝ) = -x := by
  simp only [toReal, toRat_neg, Rat.cast_neg]

@[simp] lemma Dyadic.toReal_add (x y : Dyadic) : ((x + y : Dyadic) : ℝ) = x + y := by
  simp only [toReal, toRat_add, Rat.cast_add]

@[simp] lemma Dyadic.toReal_sub (x y : Dyadic) : ((x - y : Dyadic) : ℝ) = x - y := by
  simp only [toReal, toRat_sub, Rat.cast_sub]

@[simp] lemma Dyadic.toReal_mul (x y : Dyadic) : ((x * y : Dyadic) : ℝ) = x * y := by
  simp only [toReal, toRat_mul, Rat.cast_mul]

@[simp] lemma Dyadic.toReal_pow (x : Dyadic) (n : ℕ) : ((x ^ n : Dyadic) : ℝ) = x ^ n := by
  simp only [toReal, toRat_pow, Rat.cast_pow]

@[simp] lemma Dyadic.toReal_natCast (n : ℕ) : ((n : Dyadic) : ℝ) = n := by
  simp only [toReal, toRat_natCast, Rat.cast_natCast]

@[simp] lemma Dyadic.toReal_intCast (n : ℤ) : ((n : Dyadic) : ℝ) = n := by
  simp only [toReal, toRat_intCast, Rat.cast_intCast]

@[simp] lemma Dyadic.toReal_shiftRightNat (x : Dyadic) (k : ℕ) :
    ((x >>> k : Dyadic) : ℝ) = x / 2 ^ k := by
  simp only [toReal, toRat_shiftRightNat, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]

/-- Dyadic upper bound on `√2` -/
def Dyadic.ceil_sqrt2 (p : ℕ) : Dyadic := .ofIntWithPrec (Nat.sqrt (1 <<< (2 * p + 1) - 1) + 1) p

/-- Dyadic upper bound on `(√2)⁻¹` -/
def Dyadic.ceil_sqrt2_inv (p : ℕ) : Dyadic := ceil_sqrt2 p >>> 1

@[bound] lemma Dyadic.le_toRat_ceil_sqrt2 {p : ℕ} : √2 ≤ (Dyadic.ceil_sqrt2 p).toRat := by
  simp only [ceil_sqrt2, Nat.shiftLeft_eq_mul_pow, _root_.one_mul,
    toRat_ofIntWithPrec_eq_mul_two_pow, Int.cast_add, Int.cast_natCast, Int.cast_one, zpow_neg,
    zpow_natCast, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_one, Rat.cast_inv,
    Rat.cast_pow, Rat.cast_ofNat]
  rw [Real.sqrt_le_iff]
  refine ⟨by bound, ?_⟩
  rw [mul_pow, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), ← pow_mul, ← pow_succ',
    Nat.mul_comm p]
  norm_cast
  generalize ha : 2 ^ (2 * p + 1) = a
  simp only [pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  have b := Nat.sqrt_le_add (a - 1)
  omega

@[bound] lemma Dyadic.le_toRat_ceil_sqrt2_inv {p : ℕ} :
    (√2)⁻¹ ≤ (Dyadic.ceil_sqrt2_inv p).toRat := by
  have e : (√2)⁻¹ = √2 / 2 := by grind
  simp only [ceil_sqrt2_inv, toRat_shiftRightNat, pow_one, Rat.cast_div, Rat.cast_ofNat, e]
  bound

@[bound] lemma Dyadic.le_ceil_sqrt2 {p : ℕ} : √2 ≤ Dyadic.ceil_sqrt2 p := le_toRat_ceil_sqrt2
@[bound] lemma Dyadic.le_ceil_sqrt2_inv {p : ℕ} : (√2)⁻¹ ≤ Dyadic.ceil_sqrt2_inv p :=
  le_toRat_ceil_sqrt2_inv

@[bound] lemma Dyadic.ceil_sqrt2_nonneg {p : ℕ} : 0 ≤ Dyadic.ceil_sqrt2 p := by
  rw [← Dyadic.toRat_le_toRat_iff, ← Rat.cast_le (K := ℝ)]
  exact le_trans (by simp) Dyadic.le_ceil_sqrt2

@[bound] lemma Dyadic.ceil_sqrt2_inv_nonneg {p : ℕ} : 0 ≤ Dyadic.ceil_sqrt2_inv p := by
  rw [← Dyadic.toRat_le_toRat_iff, ← Rat.cast_le (K := ℝ)]
  exact le_trans (by simp) Dyadic.le_ceil_sqrt2_inv

instance Dyadic.instLinearOrder : LinearOrder Dyadic where
  le_refl x := Dyadic.le_refl x
  le_trans x y z := Dyadic.le_trans
  le_antisymm x y := Dyadic.le_antisymm
  le_total x y := Dyadic.le_total x y
  toDecidableLE := Dyadic.instDecidableLE
  lt_iff_le_not_ge x y := by grind

@[bound] public alias ⟨_, Bound.dyadic_toRat_le_toRat⟩ := Dyadic.toRat_le_toRat_iff

instance Dyadic.instIsOrderedRing : IsOrderedRing Dyadic where
  add_le_add_left := by grind
  zero_le_one := by grind
  mul_le_mul_of_nonneg_left a a0 b c bc := by rw [← Dyadic.toRat_le_toRat_iff]; simp; bound
  mul_le_mul_of_nonneg_right a a0 b c bc := by rw [← Dyadic.toRat_le_toRat_iff]; simp; bound

@[bound] lemma Dyadic.le_roundUp_of_le {x : ℝ} {y : Dyadic} {p : ℤ} (xy : x ≤ y.toRat) :
    x ≤ (y.roundUp p).toRat := le_trans xy (by bound)

@[bound] lemma Dyadic.roundUp_nonneg {x : Dyadic} {p : ℤ} (x0 : 0 ≤ x) : 0 ≤ x.roundUp p :=
  le_trans x0 Dyadic.le_roundUp

@[bound] lemma Dyadic.ofIntWithPrec_nonneg {n k : ℤ} (n0 : 0 ≤ n) :
    0 ≤ Dyadic.ofIntWithPrec n k := by
  rw [← Dyadic.toRat_le_toRat_iff]
  simp only [toRat_zero, toRat_ofIntWithPrec_eq_mul_two_pow]
  bound

@[bound] lemma Dyadic.shiftRightNat_nonneg {x : Dyadic} {k : ℕ} (x0 : 0 ≤ x) : 0 ≤ x >>> k := by
  rw [← Dyadic.toRat_le_toRat_iff]
  simp
  bound

/-- Unoptimised! -/
def Dyadic.ceil (x : Dyadic) : ℤ := ⌈x.toRat⌉

@[bound] lemma Dyadic.le_ceil {x : Dyadic} : x ≤ x.ceil := by
  rw [← Dyadic.toRat_le_toRat_iff, Dyadic.ceil]
  simp only [toRat_intCast]
  apply Int.le_ceil

instance Dyadic.NeZeroOne : NeZero (1 : Dyadic) := ⟨by decide⟩

lemma Dyadic.shiftLeftNat_eq_mul_pow {x : Dyadic} {k : ℕ} : x <<< k = x * 2 ^ k := by
  cases x with
  | zero => rfl
  | ofOdd x n h =>
    simp only [instHShiftLeftNat, instHShiftLeftInt, Dyadic.shiftLeft, Dyadic.zero_eq, ← toRat_inj,
      toRat_ofOdd_eq_mul_two_pow, neg_sub, toRat_mul, zpow_neg, toRat_pow,
      (by decide : toRat 2 = 2)]
    rw [zpow_sub₀ (by decide), zpow_natCast]
    ring

/-!
### Decimal conversion
-/

def Dyadic.toDecimal : Dyadic → Decimal
  | .zero => 0
  | .ofOdd n k _ =>
    if 0 ≤ k then ⟨n * 5 ^ k.toNat, -k⟩
    else ⟨n * 2 ^ (-k).toNat, 0⟩

@[simp] lemma Dyadic.val_toDecimal (x : Dyadic) : x.toDecimal.val = x.toRat := by
  cases' x with n k _
  · simp [toDecimal]
  · simp only [toDecimal]
    split_ifs with k0
    · simp only [Decimal.val_eq, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, zpow_neg,
        ← div_eq_mul_inv, toRat_ofOdd_eq_mul_two_pow, Rat.cast_div, Rat.cast_intCast, Rat.cast_zpow,
        Rat.cast_ofNat]
      rw [div_eq_iff (by positivity), div_mul_eq_mul_div₀, mul_div_assoc, ← div_zpow]
      nth_rw 2 [← Int.toNat_of_nonneg k0]
      simp only [zpow_natCast]
      norm_num
    · simp only [Decimal.val_eq, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, zpow_zero,
        _root_.mul_one, toRat_ofOdd_eq_mul_two_pow, zpow_neg, Rat.cast_mul, Rat.cast_intCast,
        Rat.cast_inv, Rat.cast_zpow, Rat.cast_ofNat, mul_eq_mul_left_iff, Int.cast_eq_zero]
      have e : k = -(-k).toNat := by omega
      nth_rw 2 [e]
      simp only [zpow_neg, inv_inv, zpow_natCast, true_or]

instance : ToString Dyadic where
  toString x := reprStr x
