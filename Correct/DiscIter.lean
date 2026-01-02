import Ray.Multibrot.Basic
import Render.DiscIter

/-!
## Mandelbrot iteration using `Disc` is correct
-/

open Function (uncurry)
open Set

variable {s n : ℕ} {t r e : Dyadic} {c' z' : ℂ}

/-- If we exceed the threshold, we escape radius `t` -/
lemma escape_of_threshold_lt {t e : Dyadic} {r' e' : ℝ} {q : NormSq s r' e'} {q' : ℝ}
    (ee : e' ≤ e.toRat) (a : approx q q') (lt : threshold s t e < q.a) :
    t.toRat ^ 2 < q' := by
  have le_q' : q.val - e.toRat ≤ q' := by simp [NormSq.approx_def, abs_le] at a; linarith
  refine lt_of_lt_of_le ?_ le_q'
  simp only [threshold, Dyadic.monoidPow_eq_instPowNat, ← Nat.cast_lt (α := ℤ)] at lt
  replace lt := lt_of_le_of_lt (Int.self_le_toNat _) lt
  rw [← Int.cast_lt (R := Dyadic)] at lt
  replace lt := lt_of_le_of_lt Dyadic.le_ceil lt
  simp only [Dyadic.shiftLeftNat_eq_mul_pow, Int.cast_natCast, ← Dyadic.toRat_lt_toRat_iff,
    Dyadic.toRat_mul, Dyadic.toRat_add, Dyadic.toRat_pow, Dyadic.toRat_natCast] at lt
  simp only [NormSq.val, lt_sub_iff_add_lt, Nat.ofNat_pos, pow_pos, lt_div_iff₀]
  norm_cast
  refine lt_of_le_of_lt ?_ lt
  simp only [Nat.cast_pow, Nat.cast_ofNat, (by decide : Dyadic.toRat 2 = 2), le_refl]

/-- All correctness property of `Bounds.Iter` -/
def Bounds.Iter.correct {b : Bounds s t r e n} (c' z' : ℂ) : b.Iter → Prop
  | .limit w => approx w ((f' 2 c')^[n] z')
  | .escape k _ w _ _ _ _ =>
      let w' := (f' 2 c')^[k] z'
      approx w w' ∧ t < ‖w'‖

/-- `Disc` iteration is conservative -/
lemma Bounds.iterate_correct' (b : Bounds s t r e n) {c : Disc (2 * s) r 0} {k i : ℕ}
    {z : Disc s (b.r' k) (b.e' k)} (ca : approx c c') (za : approx z ((f' 2 c')^[k] z'))
    {eq : k + i = n} : (b.iterate' c k z i eq).correct c' z' := by
  induction' i with i h generalizing k
  · simp only [add_zero] at eq
    simpa only [Iter.correct, iterate', Disc.approx_cast_iff, eq] using za
  · have wa : approx ((z.sqr + c).lower s (by bound)) ((f' 2 c')^[k+1] z') := by
      simp only [f', Function.iterate_succ_apply']
      approx
    simp only [iterate', Disc.snd_sqr_and_normSq, Disc.fst_sqr_and_normSq]
    split_ifs with lt
    · refine ⟨za, ?_⟩
      rw [← sq_lt_sq₀ (by bound) (by bound)]
      simp only [b_eq_apply_nat, Bound.th_eq] at lt
      refine escape_of_threshold_lt ?_ ?_ lt
      · simp [← Dyadic.toReal_def]
        bound
      · approx
    · apply h
      exact wa

/-- `Disc` iteration is conservative -/
lemma Bounds.iterate_correct (b : Bounds s t r e n) {c : Disc (2 * s) r 0} (z : Disc s r e)
    (ca : approx c c') (za : approx z z') :
    (b.iterate c z).correct c' z' :=
  b.iterate_correct' ca (by simpa)
