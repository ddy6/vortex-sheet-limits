import VortexSheets.TransformBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Poisson inversion for signed line data

After Fubini, the substitution `t = x + ε u` leaves the fixed probability
density `1 / (π (1 + u²))`. The bounded convergence step uses the absolute
weight, so no assumption on its sign or on the support is needed.
-/

noncomputable section
namespace VortexSheets.LineData
open MeasureTheory Filter Topology Real Set

variable {X : Type} [MeasurableSpace X] (l : LineData X) {f : ℝ → ℝ} {ε B : ℝ}

private def profile (u : ℝ) : ℝ := (1 + u ^ 2)⁻¹ / π

private theorem profile_nonneg (u : ℝ) : 0 ≤ profile u := by unfold profile; positivity

private theorem measurable_profile : Measurable profile :=
  (measurable_const.add (measurable_id.pow_const 2)).inv.div_const π

private theorem integrable_profile : Integrable profile :=
  integrable_inv_one_add_sq.div_const π

private theorem integral_profile : (∫ u, profile u) = 1 := by
  unfold profile
  rw [integral_div, integral_univ_inv_one_add_sq, div_self pi_ne_zero]

private def average (f : ℝ → ℝ) (ε x : ℝ) : ℝ :=
  ∫ u, f (x + ε * u) * profile u

private theorem measurable_average (hf : Continuous f) (ε : ℝ) : Measurable (average f ε) := by
  have hm : Measurable (Function.uncurry (fun x u => f (x + ε * u) * profile u)) :=
    (hf.measurable.comp (measurable_fst.add (measurable_const.mul measurable_snd))).mul
      (measurable_profile.comp measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_right.measurable

private theorem profile_bound (hb : ∀ t, |f t| ≤ B) (ε x u : ℝ) :
    ‖f (x + ε * u) * profile u‖ ≤ B * profile u := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (profile_nonneg u)]
  exact mul_le_mul_of_nonneg_right (hb _) (profile_nonneg u)

private theorem average_bound (hb : ∀ t, |f t| ≤ B) (ε x : ℝ) : |average f ε x| ≤ B := by
  rw [← Real.norm_eq_abs, average]
  refine (norm_integral_le_of_norm_le (integrable_profile.const_mul B)
    (ae_of_all _ (profile_bound hb ε x))).trans ?_
  rw [integral_const_mul, integral_profile, mul_one]

private theorem tendsto_average (hf : Continuous f) (hb : ∀ t, |f t| ≤ B) (x : ℝ) :
    Tendsto (fun ε => average f ε x) (𝓝[>] 0) (𝓝 (f x)) := by
  have ht : Tendsto (fun ε => average f ε x) (𝓝[>] 0) (𝓝 (∫ u, f x * profile u)) := by
    unfold average
    refine tendsto_integral_filter_of_dominated_convergence (fun u => B * profile u)
      (Eventually.of_forall fun ε => ?_) (Eventually.of_forall fun ε => ?_)
      (integrable_profile.const_mul B) (ae_of_all _ fun u => ?_)
    · exact ((hf.measurable.comp (measurable_const.add
        (measurable_const.mul measurable_id))).mul measurable_profile).aestronglyMeasurable
    · exact ae_of_all _ (profile_bound hb ε x)
    · have hx : Tendsto (fun ε : ℝ => x + ε * u) (𝓝[>] 0) (𝓝 x) := by
        have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
        simpa only [zero_mul, add_zero] using (h0.mul_const u).const_add x
      exact ((hf.tendsto x).comp hx).mul_const _
  rwa [integral_const_mul, integral_profile, mul_one] at ht

private def kernel (ε t x : ℝ) : ℝ :=
  -(resolvent ((t : ℂ) + (ε : ℂ) * Complex.I) x).im / π

private theorem kernel_eq (ε t x : ℝ) :
    kernel ε t x = ε / ((t - x)^2 + ε^2) / π := by
  simp [kernel, resolvent, Complex.inv_im, Complex.normSq_apply, sq, neg_div]

private theorem kernel_bound (hε : 0 < ε) (t x : ℝ) : |kernel ε t x| ≤ ε⁻¹ / π := by
  have hz : 0 < ((t : ℂ) + (ε : ℂ) * Complex.I).im := by simpa using hε
  rw [kernel, abs_div, abs_neg, abs_of_pos pi_pos]
  apply div_le_div_of_nonneg_right _ pi_pos.le
  simpa using (Complex.abs_im_le_norm _).trans (norm_resolvent_le hz x)

private theorem kernel_rescale (hε : 0 < ε) (x u : ℝ) :
    ε * kernel ε (x + ε * u) x = profile u := by
  rw [kernel_eq, add_sub_cancel_left, profile, mul_pow,
    show ε ^ 2 * u ^ 2 + ε ^ 2 = ε ^ 2 * (1 + u ^ 2) by ring]
  have h : 0 < 1 + u ^ 2 := by positivity
  field_simp

private theorem integral_rescale (g : ℝ → ℝ) (hε : 0 < ε) (x : ℝ) :
    (∫ t, g t) = ∫ u, ε * g (x + ε * u) := by
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun v => g (x + v)) ε,
    integral_add_left_eq_self, smul_eq_mul, abs_of_pos (inv_pos.mpr hε),
    mul_inv_cancel_left₀ hε.ne']

private theorem kernel_average (hε : 0 < ε) (f : ℝ → ℝ) (x : ℝ) :
    (∫ t, f t * kernel ε t x) = average f ε x := by
  rw [integral_rescale _ hε x, average]
  simp_rw [mul_left_comm ε (f _), kernel_rescale hε]

private theorem neg_im_G_div_pi (hε : 0 < ε) (t : ℝ) :
    -(l.G ((t : ℂ) + (ε : ℂ) * Complex.I)).im / π =
      ∫ x, l.weight x * kernel ε t (l.coord x) ∂l.base := by
  have hz : 0 < ((t : ℂ) + (ε : ℂ) * Complex.I).im := by simpa using hε
  have h := integral_im (l.integrable_resolvent hz)
  simp only [RCLike.im_to_complex, Complex.smul_im, smul_eq_mul] at h
  rw [G, cEval, ← h, ← integral_neg, ← integral_div]
  simp only [kernel, ← mul_div_assoc, mul_neg]

private theorem integrable_kernel_product (hf : Continuous f) (hc : HasCompactSupport f)
    (hε : 0 < ε) :
    Integrable (Function.uncurry (fun t x => f t * (l.weight x * kernel ε t (l.coord x))))
      (volume.prod l.base) := by
  have hm : Measurable (fun z : ℝ × X => kernel ε z.1 (l.coord z.2)) := by
    simp_rw [kernel_eq]
    have h := l.coordMeas
    fun_prop
  have hi : Integrable f := hf.integrable_of_hasCompactSupport hc
  have hm' : Measurable (fun z : ℝ × X => f z.1 * (l.weight z.2 * kernel ε z.1 (l.coord z.2))) :=
    (hf.measurable.comp measurable_fst).mul ((l.meas.comp measurable_snd).mul hm)
  refine ((hi.abs.mul_prod l.integ.abs).mul_const (ε⁻¹ / π)).mono'
    hm'.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  simp only [Function.uncurry, Real.norm_eq_abs, abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (kernel_bound hε _ _)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- Evaluate the smoothed density by first averaging the test function. -/
private theorem integral_poisson_eq (hf : Continuous f) (hc : HasCompactSupport f) (hε : 0 < ε) :
    (∫ t : ℝ, f t * (-(l.G ((t : ℂ) + (ε : ℂ) * Complex.I)).im / π)) =
      l.eval (average f ε) := by
  simp_rw [l.neg_im_G_div_pi hε, ← integral_const_mul]
  rw [integral_integral_swap (l.integrable_kernel_product hf hc hε)]
  unfold eval
  simp_rw [mul_left_comm (f _) (l.weight _), integral_const_mul, kernel_average hε]

/-- Signed Poisson inversion against every compactly supported continuous test. -/
theorem poisson_inversion (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun ε : ℝ => ∫ t : ℝ, f t * (-(l.G ((t : ℂ) + (ε : ℂ) * Complex.I)).im / π))
      (𝓝[>] 0) (𝓝 (l.eval f)) := by
  obtain ⟨B, hB⟩ := hf.abs.bddAbove_range_of_hasCompactSupport hc.abs
  have hb (t : ℝ) : |f t| ≤ B := hB (mem_range_self t)
  refine (l.tendsto_eval (measurable_average hf) (average_bound hb)
    (tendsto_average hf hb)).congr' ?_
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  exact hpos.mono fun _ hε => (l.integral_poisson_eq hf hc hε).symm

theorem Nonzero.G_nonzero {l : LineData X} (hl : l.Nonzero) :
    ∃ z : ℂ, 0 < z.im ∧ l.G z ≠ 0 := by
  obtain ⟨f, hf, hc, hn⟩ := hl
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, hne⟩ := (hpos.and ((l.poisson_inversion hf hc).eventually_ne hn)).exists
  by_contra h
  push Not at h
  apply hne
  have hz (t : ℝ) := h ((t : ℂ) + (ε : ℂ) * Complex.I) (by simpa using hε)
  simp [hz]

end VortexSheets.LineData
