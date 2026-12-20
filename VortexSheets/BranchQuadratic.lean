import VortexSheets.BranchBasic

/-!
# Nondegeneracy of the quadratic equation

If the constant term vanishes, the transform must equal either zero
or an affine function whose norm is nondecreasing on each upward ray.
Continuity and decay at infinity force the zero solution.
-/

noncomputable section
namespace VortexSheets.LineData
open MeasureTheory Set

variable {X : Type} [MeasurableSpace X] {l : LineData X} {b Ω c : ℝ}

private theorem norm_affine_mono (b Ω x : ℝ) {y Y : ℝ} (hy : 0 < y) (hY : y ≤ Y) :
    ‖(4 * Real.pi : ℂ) * ((b : ℂ) + Ω * verticalPoint x y)‖ ≤
      ‖(4 * Real.pi : ℂ) * ((b : ℂ) + Ω * verticalPoint x Y)‖ := by
  simp only [norm_mul (4 * Real.pi : ℂ)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (4 * Real.pi : ℂ))
  rw [← sq_le_sq₀ (norm_nonneg ((b : ℂ) + Ω * verticalPoint x y))
    (norm_nonneg ((b : ℂ) + Ω * verticalPoint x Y))]
  rw [Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, verticalPoint_re,
    verticalPoint_im, zero_add]
  refine add_le_add le_rfl ?_
  rw [← sq, ← sq, mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.le hY _) (sq_nonneg _)

/-- Neither the angular velocity nor the circulation can vanish if the
transform is nonzero somewhere in the upper half-plane. -/
theorem Quadratic.nonzero (h : l.Quadratic b Ω)
    (hg : ∃ z : ℂ, 0 < z.im ∧ l.G z ≠ 0) : Ω ≠ 0 ∧ l.circulation ≠ 0 := by
  suffices hn : (Ω : ℂ) * (l.circulation : ℂ) ≠ 0 by
    simpa only [ne_eq, mul_eq_zero, Complex.ofReal_eq_zero, not_or] using hn
  intro hzero
  have hfac (z : ℂ) (hz : 0 < z.im) :
      l.G z = 0 ∨ l.G z = (4 * Real.pi : ℂ) * ((b : ℂ) + Ω * z) := by
    have he := h z hz
    rw [hzero, sub_zero, ← mul_assoc, sq] at he
    have hp : (l.G z - (4 * Real.pi : ℂ) * ((b : ℂ) + Ω * z)) * l.G z = 0 := by
      rw [sub_mul, he, sub_self]
    exact (mul_eq_zero.mp hp).symm.imp_right sub_eq_zero.mp
  obtain ⟨z, hz, hgz⟩ := hg
  have heq := (hfac z hz).resolve_left hgz
  have hpos := norm_pos_iff.mpr hgz
  obtain ⟨Y, hY, hsmall⟩ := l.exists_high_small_G z.re z.im (half_pos hpos)
  have hc : ContinuousOn (fun y => ‖l.G (verticalPoint z.re y)‖) (Icc z.im Y) := by
    intro y hy
    have hv : 0 < (verticalPoint z.re y).im := by simpa using hz.trans_le hy.1
    exact ((l.continuousAt_G hv).comp (continuous_verticalPoint z.re).continuousAt).norm
      |>.continuousWithinAt
  obtain ⟨y, hy, he⟩ := intermediate_value_Icc' hY.le hc
    (show ‖l.G z‖ / 2 ∈ Icc _ _ from ⟨hsmall.le, by simp⟩)
  change ‖l.G (verticalPoint z.re y)‖ = ‖l.G z‖ / 2 at he
  have hm := norm_affine_mono b Ω z.re hz hy.1
  rw [verticalPoint_re_im, ← heq] at hm
  rcases hfac (verticalPoint z.re y) (by simpa using hz.trans_le hy.1) with h0 | ha
  · rw [h0, norm_zero] at he
    exact (half_pos hpos).ne he
  · rw [← ha, he] at hm
    exact (half_lt_self hpos).not_ge hm

/-- Completing the square before determining the sign of the squared radius. -/
theorem Quadratic.branch_sq (h : l.Quadratic b Ω) (hΩ : Ω ≠ 0) (hb : b = -(Ω * c))
    {z : ℂ} (hz : 0 < z.im) :
    l.branch c Ω z ^ 2 = (z - (c : ℂ)) ^ 2 - ((l.circulation / (Real.pi * Ω) : ℝ) : ℂ) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hw : (Ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩ
  have he := h z hz
  rw [hb, Complex.ofReal_neg, Complex.ofReal_mul] at he
  rw [branch, Complex.ofReal_div, Complex.ofReal_mul]
  field_simp
  linear_combination he

end VortexSheets.LineData
