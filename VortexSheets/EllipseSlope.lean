import VortexSheets.Ellipse
import VortexSheets.TransportIntegrable
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Integration over lines of fixed slope

Writing the displacement as `(s,s t)` gives the Jacobian `|s|`. The line
`s = 0` has zero area. On every other vertical slice the change of variable
is a one-dimensional dilation. Applying the same formula to the norm
justifies Fubini in the new coordinates.
-/

noncomputable section
namespace VortexSheets
open MeasureTheory Set

private theorem scale_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {s : ℝ} (hs : s ≠ 0) :
    (∫ t, |s| • f (s * t)) = ∫ y, f y := by
  rw [integral_smul, Measure.integral_comp_mul_left, smul_smul, abs_inv,
    mul_inv_cancel₀ (abs_ne_zero.mpr hs), one_smul]

/-- A planar integral can be evaluated by first integrating along each line
through the origin. The resulting function of the slope is integrable. -/
theorem integral_by_slope (F : Plane → Plane) (hm : Measurable F) (hi : Integrable F) :
    Integrable (fun t : ℝ => ∫ s : ℝ, |s| • F (s, s * t)) ∧
    (∫ z, F z) = ∫ t : ℝ, ∫ s : ℝ, |s| • F (s, s * t) := by
  have hne : ∀ᵐ s : ℝ, s ≠ 0 := by
    simp only [ae_iff, not_not, setOf_eq_eq_singleton, measure_singleton]
  change Integrable F ((volume : Measure ℝ).prod volume) at hi
  let G : Plane → Plane := fun z => |z.1| • F (z.1, z.1 * z.2)
  have hGm : Measurable G :=
    continuous_fst.abs.measurable.smul (hm.comp (measurable_fst.prodMk (measurable_fst.mul measurable_snd)))
  have hG : Integrable G ((volume : Measure ℝ).prod volume) := by
    refine (integrable_prod_iff hGm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [hne, hi.prod_right_ae] with s hs hsF
      exact (hsF.comp_mul_left' hs).smul |s|
    · refine hi.integral_norm_prod_left.congr ?_
      filter_upwards [hne] with s hs
      change (∫ y, ‖F (s, y)‖) = ∫ t, ‖|s| • F (s, s * t)‖
      simp_rw [norm_smul, Real.norm_eq_abs, abs_abs]
      exact (scale_integral (fun y => ‖F (s, y)‖) hs).symm
  refine ⟨hG.integral_prod_right, ?_⟩
  refine (integral_prod F hi).trans (Eq.trans ?_ (integral_prod_symm G hG))
  rw [integral_prod G hG]
  apply integral_congr_ae
  filter_upwards [hne] with s hs
  exact (scale_integral (fun y => F (s, y)) hs).symm


/-- Displacement form of the unit-strength patch kernel at `p`. -/
def ellipseKernel (c R e : ℝ) (p z : Plane) : Plane :=
  {z | p + z ∈ ellipseSet c R e}.indicator (fun z => biotSavartKernel (-z)) z

variable {R e : ℝ}

theorem measurable_ellipseKernel (c R e : ℝ) (p : Plane) :
    Measurable (ellipseKernel c R e p) :=
  (measurable_biotSavartKernel.comp measurable_neg).indicator
    ((measurableSet_ellipseSet c R e).preimage (measurable_const.add measurable_id))

theorem integrable_ellipseKernel (c : ℝ) (hR : 0 < R) (he : 0 < e) (p : Plane) :
    Integrable (ellipseKernel c R e p) := by
  obtain ⟨r, hr⟩ := (isBounded_ellipseSet c hR he).subset_closedBall p
  have hs : MeasurableSet {z | p + z ∈ ellipseSet c R e} :=
    (measurableSet_ellipseSet c R e).preimage (measurable_const.add measurable_id)
  have hi := ((integrableOn_biotSavartKernel r).integrable_indicator
    measurableSet_closedBall).neg.indicator hs
  refine hi.congr (ae_of_all _ fun z => ?_)
  by_cases hz : p + z ∈ ellipseSet c R e
  · have hzr : z ∈ Metric.closedBall 0 r := by
      have h := hr hz
      rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, ← dist_zero_right,
        ← Metric.mem_closedBall] at h
    unfold ellipseKernel
    rw [indicator_of_mem (show z ∈ {z | p + z ∈ ellipseSet c R e} from hz),
      indicator_of_mem (show z ∈ {z | p + z ∈ ellipseSet c R e} from hz),
      Pi.neg_apply, indicator_of_mem hzr, biotSavartKernel_neg]
  · simp [ellipseKernel, indicator, hz]

/-- Translate to the evaluation point and take out the constant strength. -/
theorem biotSavartVelocity_ellipse_eq_integral (c R e Ω : ℝ) (p : Plane) :
    biotSavartVelocity (ellipseDensity c R e Ω) p =
      (Ω * R / e) • ∫ z, ellipseKernel c R e p z := by
  letI : (volume : Measure Plane).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℝ).prod volume : Measure Plane).IsAddHaarMeasure
  unfold biotSavartVelocity
  rw [← integral_add_left_eq_self _ p, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : p + z ∈ ellipseSet c R e <;> simp [ellipseDensity, ellipseKernel, indicator, hz]

end VortexSheets
