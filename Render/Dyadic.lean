import Interval.Approx.Dyadic
import Interval.Misc.Decimal
import Mathlib.Data.Int.Bitwise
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

@[simp] lemma Dyadic.toReal_zero : ((0 : Dyadic) : ℝ) = 0 := by simp [toReal_def]
@[simp] lemma Dyadic.toReal_one : ((1 : Dyadic) : ℝ) = 1 := by simp [toReal_def]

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

@[simp] lemma Dyadic.toReal_le (x y : Dyadic) : (x : ℝ) ≤ y ↔ x ≤ y := by simp [toReal_def]
@[simp] lemma Dyadic.toReal_lt (x y : Dyadic) : (x : ℝ) < y ↔ x < y := by simp [toReal_def]
@[bound] public alias ⟨_, Bound.dyadic_toReal_le⟩ := Dyadic.toReal_le
@[bound] public alias ⟨_, Bound.dyadic_toReal_lt⟩ := Dyadic.toReal_lt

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

/-- Dyadic upper bound on sqrt -/
def Dyadic.sqrtUp (x : Dyadic) (p : ℕ) : Dyadic := match x with
  | .zero => 0
  | .ofOdd n s _ =>
    if n ≤ 0 then 0 else
    let n := n.toNat
    let e' := 2 * p - n.log2
    let e := e' + if Odd (s + e') then 1 else 0
    let n := n <<< e
    let s := s + e
    .ofIntWithPrec (Nat.sqrt (n - 1) + 1) (s >>> (1 : ℕ))

/-- Ceiling sqrt for `ℕ` -/
@[bound] lemma Nat.le_sq_succ_sqrt_pred (n : ℕ) : n ≤ ((n - 1).sqrt + 1) ^ 2 := by
  simp only [pow_two, mul_add, add_mul, one_mul, mul_one]
  have h := Nat.sqrt_le_add (n - 1)
  omega

@[bound] lemma Dyadic.sqrtUp_nonneg (x : Dyadic) (p : ℕ) : 0 ≤ x.sqrtUp p := by
  match x with
  | zero => simp [sqrtUp]
  | ofOdd n s _ =>
    simp only [sqrtUp, Nat.cast_add, Nat.cast_ite, Nat.cast_one, CharP.cast_eq_zero, ge_iff_le]
    split_ifs <;> bound

/-- Our square root rounds up -/
@[bound] lemma Dyadic.le_sqrtUp (x : Dyadic) (p : ℕ) : √(x : ℝ) ≤ x.sqrtUp p := by
  match x with
  | zero => simp [sqrtUp]
  | ofOdd n s _ =>
    simp only [sqrtUp]
    generalize hn' : n.toNat = n'
    generalize 2 * p - n'.log2 = e'
    generalize he : (e' + if Odd (s + e') then 1 else 0) = e
    split_ifs with n0
    · rw [Real.sqrt_eq_zero_of_nonpos]
      · simp
      · simp only [toReal_def, toRat_ofOdd_eq_mul_two_pow, zpow_neg, Rat.cast_mul,
          Rat.cast_intCast, Rat.cast_inv, Rat.cast_zpow, Rat.cast_ofNat]
        exact mul_nonpos_of_nonpos_of_nonneg (by simpa) (by bound)
    · simp only [not_le] at n0
      have even : Even (s + e) := by
        rw [← he]
        split_ifs with o
        all_goals simp only [Int.odd_iff, Int.even_iff] at o ⊢; omega
      have le := Nat.le_sq_succ_sqrt_pred (n' <<< e)
      simp only [← Nat.cast_le (α := ℝ), Nat.cast_pow, Nat.cast_add, Nat.cast_one] at le
      simp only [toReal_def, toRat_ofOdd_eq_mul_two_pow, zpow_neg, Rat.cast_mul, Rat.cast_intCast,
        Rat.cast_inv, Rat.cast_zpow, Rat.cast_ofNat, toRat_ofIntWithPrec_eq_mul_two_pow,
        Int.cast_add, Int.cast_natCast, Int.cast_one, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
      rw [← sq_le_sq₀ (by bound) (by bound), Real.sq_sqrt (by bound), mul_pow]
      grw [← le]
      apply le_of_eq
      simp only [Nat.shiftLeft_eq_mul_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        ← zpow_natCast, Int.shiftRight_eq_div_pow, pow_one, inv_zpow', Int.reduceNeg, zpow_neg,
        ← zpow_mul, Int.ediv_two_mul_two_of_even even, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zpow_add₀, mul_inv_rev, ← _root_.mul_assoc, mul_eq_mul_right_iff,
        inv_eq_zero]
      have nn : (n : ℝ) = n' := by norm_cast; rw [← hn', Int.toNat_of_nonneg n0.le]
      rw [_root_.mul_assoc, mul_inv_cancel₀ (by positivity), _root_.mul_one, nn]
      simp only [true_or]

/-- Our square root rounds up, `ℕ` case -/
@[bound] lemma Dyadic.le_sqrtUp_nat (n : ℕ) (p : ℕ) : √(n : ℝ) ≤ (n : Dyadic).sqrtUp p := by
  have e : (n : ℝ) = (n : Dyadic) := by simp
  rw [e]
  bound

/-- Our square root rounds up -/
@[bound] lemma Dyadic.le_sq_sqrtUp (x : Dyadic) (p : ℕ) : x ≤ x.sqrtUp p ^ 2 := by
  by_cases x0 : 0 ≤ x
  · have h := Dyadic.le_sqrtUp x p
    rwa [← sq_le_sq₀ (by bound) (by bound), Real.sq_sqrt (by bound), ← toReal_pow, toReal_le] at h
  · trans 0
    · exact (not_le.mp x0).le
    · bound

/-- Our square root rounds up, `ℕ` case -/
@[bound] lemma Dyadic.le_sq_toReal_sqrtUp_nat (n : ℕ) (p : ℕ) :
    (n : ℝ) ≤ (n : Dyadic).sqrtUp p ^ 2 := by
  trans ((n : Dyadic) : ℝ)
  · simp
  · rw [← Dyadic.toReal_pow, Dyadic.toReal_le]
    bound

/-- Dyadic upper bound on `√2` -/
def Dyadic.ceil_sqrt2 (p : ℕ) : Dyadic := (2 : Dyadic).sqrtUp p

/-- Dyadic upper bound on `(√2)⁻¹` -/
def Dyadic.ceil_sqrt2_inv (p : ℕ) : Dyadic := ((1 : Dyadic) >>> 1).sqrtUp p

@[bound] lemma Dyadic.le_ceil_sqrt2 {p : ℕ} : √2 ≤ Dyadic.ceil_sqrt2 p :=
  le_trans (by simp) (Dyadic.le_sqrtUp _ _)

@[bound] lemma Dyadic.le_ceil_sqrt2_inv {p : ℕ} :
    (√2)⁻¹ ≤ Dyadic.ceil_sqrt2_inv p :=
  le_trans (by simp [Dyadic.toReal_shiftRightNat]) (Dyadic.le_sqrtUp _ _)

@[bound] lemma Dyadic.ceil_sqrt2_nonneg {p : ℕ} : 0 ≤ Dyadic.ceil_sqrt2 p := by
  rw [← Dyadic.toRat_le_toRat_iff, ← Rat.cast_le (K := ℝ)]
  exact le_trans (by simp) Dyadic.le_ceil_sqrt2

@[bound] lemma Dyadic.ceil_sqrt2_inv_nonneg {p : ℕ} : 0 ≤ Dyadic.ceil_sqrt2_inv p := by
  rw [← Dyadic.toRat_le_toRat_iff, ← Rat.cast_le (K := ℝ)]
  exact le_trans (by simp) Dyadic.le_ceil_sqrt2_inv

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

@[bound] lemma Dyadic.shiftRightInt_nonneg {x : Dyadic} {k : ℤ} (x0 : 0 ≤ x) : 0 ≤ x >>> k := by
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

lemma Dyadic.toRat_shiftLeftInt {x : Dyadic} {k : ℤ} : (x <<< k).toRat = x.toRat * 2 ^ k := by
  cases x with
  | zero => simp [Dyadic.instHShiftLeftInt, Dyadic.shiftLeft]; rfl
  | ofOdd x n h =>
    have t0 : (2 : ℚ) ≠ 0 := by norm_num
    simp only [instHShiftLeftInt, Dyadic.shiftLeft, toRat_ofOdd_eq_mul_two_pow, neg_sub, zpow_neg,
      zpow_sub₀ t0]
    field_simp

@[simp] lemma Dyadic.toReal_shiftLeftInt {x : Dyadic} {k : ℤ} : (x <<< k : ℝ) = x * 2 ^ k := by
  simp only [toReal_def, toRat_shiftLeftInt, Rat.cast_mul, Rat.cast_zpow, Rat.cast_ofNat]

@[bound] lemma Dyadic.shiftLeftInt_nonneg {x : Dyadic} {k : ℤ} (x0 : 0 ≤ x) : 0 ≤ x <<< k := by
  simp [← toReal_le]
  bound

@[simp] lemma Dyadic.toReal_shiftLeftNat {x : Dyadic} {k : ℕ} : (x <<< k : ℝ) = x * 2 ^ k := by
  simp only [shiftLeftNat_eq_mul_pow, toReal_def, toRat_mul, toRat_pow, toRat_two, Rat.cast_mul,
    Rat.cast_pow, Rat.cast_ofNat]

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

/-!
### Base-2 log, rounding up or down
-/

/-- `ℕ`-valued log of a `Dyadic`, rounding down -/
def Dyadic.log2 : Dyadic → ℤ
  | .zero => 0
  | .ofOdd n s _ => n.toNat.log2 - s

/-- `ℕ`-valued log of a `Dyadic`, rounding up -/
def Dyadic.log2Up : Dyadic → ℤ
  | .zero => 0
  | .ofOdd n s _ => ((n.toNat - 1).log2 + 1 : ℕ) - s

lemma Dyadic.log2_le {x : Dyadic} (x0 : 0 < x) : (1 : Dyadic) <<< x.log2 ≤ x := by
  match x with
  | zero => simp at x0
  | ofOdd n s _ =>
    simp only [← toRat_lt_toRat_iff, toRat_zero, toRat_ofOdd_eq_mul_two_pow, zpow_neg, inv_pos,
      two_zpow_pos, mul_pos_iff_of_pos_right, Int.cast_pos] at x0
    simp only [log2, ← toRat_le_toRat_iff, toRat_shiftLeftInt, toRat_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zpow_sub₀, zpow_natCast, _root_.one_mul,
      toRat_ofOdd_eq_mul_two_pow, zpow_neg, ← div_eq_mul_inv, ge_iff_le]
    refine div_le_div₀ (by bound) ?_ (by bound) (le_refl _)
    nth_rw 2 [← Int.toNat_of_nonneg x0.le]
    norm_cast
    exact Nat.log2_self_le (by omega)

lemma Dyadic.le_log2Up {x : Dyadic} (x0 : 0 ≤ x) : x ≤ (1 : Dyadic) <<< x.log2Up := by
  match x with
  | zero => simp [log2Up]; decide
  | ofOdd n s _ =>
    simp only [← toRat_le_toRat_iff, toRat_zero, toRat_ofOdd_eq_mul_two_pow, zpow_neg, inv_pos,
      two_zpow_pos, mul_nonneg_iff_of_pos_right, Int.cast_nonneg_iff] at x0
    simp only [log2Up, ← toRat_le_toRat_iff, toRat_shiftLeftInt, toRat_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zpow_sub₀, zpow_natCast, _root_.one_mul,
      toRat_ofOdd_eq_mul_two_pow, zpow_neg, ← div_eq_mul_inv, ge_iff_le]
    refine div_le_div₀ (by bound) ?_ (by bound) (le_refl _)
    nth_rw 1 [← Int.toNat_of_nonneg x0]
    norm_cast
    have h := @Nat.lt_log2_self (n.toNat - 1)
    omega
