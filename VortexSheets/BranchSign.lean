import VortexSheets.BranchBasic

/-!
# Location of the roots and choice of sign

A negative squared radius would give a simple zero in the upper half-plane.
This contradicts the local Lipschitz estimate for the square root. For a
nonnegative squared radius the root never takes a real value there, and its
asymptotic behavior fixes the sign of its imaginary part.
-/

noncomputable section
namespace VortexSheets.LineData
open MeasureTheory Set

variable {X : Type} [MeasurableSpace X] {l : LineData X} {c Ω A : ℝ}

private theorem norm_branch_above_center
    (hsq : ∀ z : ℂ, 0 < z.im → l.branch c Ω z ^ 2 = (z - (c : ℂ)) ^ 2 - (A : ℂ))
    {y : ℝ} (hy : 0 < y) : ‖l.branch c Ω (verticalPoint c y)‖ ^ 2 = |y ^ 2 + A| := by
  have he : (verticalPoint c y - (c : ℂ)) ^ 2 - (A : ℂ) = -((y ^ 2 + A : ℝ) : ℂ) := by
    simp [verticalPoint, mul_pow, Complex.I_sq]
    ring
  rw [← norm_pow, hsq _ (by simpa using hy), he, norm_neg, Complex.norm_real, Real.norm_eq_abs]

/-- A simple zero in the upper half-plane is impossible. -/
theorem branch_radius_nonneg
    (hsq : ∀ z : ℂ, 0 < z.im → l.branch c Ω z ^ 2 = (z - (c : ℂ)) ^ 2 - (A : ℂ)) :
    0 ≤ A := by
  by_contra! hneg
  let r := Real.sqrt (-A)
  have hr : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hneg)
  have hr₂ : r ^ 2 = -A := Real.sq_sqrt (neg_nonneg.mpr hneg.le)
  have hzero : l.branch c Ω (verticalPoint c r) = 0 := by
    have h := norm_branch_above_center hsq hr
    rw [hr₂, neg_add_cancel, abs_zero, sq_eq_zero_iff, norm_eq_zero] at h
    exact h
  obtain ⟨C, hC⟩ := l.branch_lipschitz_above c Ω hr
  obtain ⟨t, ht, ht'⟩ := exists_pos_mul_lt hr (C ^ 2)
  have hn : ‖verticalPoint c (r + t) - verticalPoint c r‖ = t := by
    have hd : verticalPoint c (r + t) - verticalPoint c r = (t : ℂ) * Complex.I := by
      simp [verticalPoint, add_mul]
    rw [hd, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have hb := hC (verticalPoint c (r + t)) (verticalPoint c r)
    (by simpa using ht.le) (by simp)
  rw [hzero, sub_zero, hn] at hb
  have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [norm_branch_above_center hsq (add_pos hr ht)] at hs
  have ht₂ := mul_lt_mul_of_pos_right ht' ht
  have hlow := (le_abs_self _).trans hs
  nlinarith [mul_pos hr ht, sq_nonneg t]

private theorem branch_im_ne_zero (hA : 0 ≤ A) {z : ℂ} (hz : 0 < z.im)
    (hsq : l.branch c Ω z ^ 2 = (z - (c : ℂ)) ^ 2 - (A : ℂ)) :
    (l.branch c Ω z).im ≠ 0 := by
  intro hzero
  have hi := congrArg Complex.im hsq
  have hr := congrArg Complex.re hsq
  simp [sq, hzero] at hi hr
  have hx : z.re - c = 0 := by
    apply (mul_eq_zero.mp (show (z.re - c) * z.im = 0 by nlinarith)).resolve_right hz.ne'
  rw [hx] at hr
  nlinarith [sq_nonneg (l.branch c Ω z).re, sq_pos_of_pos hz]

/-- The root is in the upper half-plane, as can be seen first at large
height and then along the vertical segment down to any given point. -/
theorem branch_im_pos (hΩ : Ω ≠ 0) (hA : 0 ≤ A)
    (hsq : ∀ z : ℂ, 0 < z.im → l.branch c Ω z ^ 2 = (z - (c : ℂ)) ^ 2 - (A : ℂ))
    {z : ℂ} (hz : 0 < z.im) : 0 < (l.branch c Ω z).im := by
  let d : ℂ := 2 * Real.pi * (Ω : ℂ)
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr (mul_ne_zero
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    (Complex.ofReal_ne_zero.mpr hΩ))
  obtain ⟨Y, hY, hs⟩ := l.exists_high_small_G z.re (max z.im 1) hd
  have hy := (le_max_left _ _).trans_lt hY
  have hh : 0 < (l.branch c Ω (verticalPoint z.re Y)).im := by
    have hlt : ‖l.G (verticalPoint z.re Y) / d‖ < 1 := by
      rw [norm_div, div_lt_iff₀ hd, one_mul]
      exact hs
    rw [branch, Complex.sub_im, Complex.sub_im, Complex.ofReal_im, sub_zero, verticalPoint_im]
    exact sub_pos.mpr (((Complex.im_le_norm _).trans_lt hlt).trans ((le_max_right _ _).trans_lt hY))
  by_contra! h
  have hc : ContinuousOn (fun y => (l.branch c Ω (verticalPoint z.re y)).im) (Icc z.im Y) := by
    intro y hy'
    have hv : 0 < (verticalPoint z.re y).im := by simpa using hz.trans_le hy'.1
    exact (Complex.continuous_im.continuousAt.comp
      ((l.continuousAt_branch c Ω hv).comp (continuous_verticalPoint z.re).continuousAt))
      |>.continuousWithinAt
  obtain ⟨y, hmem, heq⟩ := intermediate_value_Icc hy.le hc
    (show (0 : ℝ) ∈ Icc _ _ from ⟨by simpa using h, hh.le⟩)
  have hv : 0 < (verticalPoint z.re y).im := by simpa using hz.trans_le hmem.1
  exact branch_im_ne_zero hA hv (hsq _ hv) heq

end VortexSheets.LineData
