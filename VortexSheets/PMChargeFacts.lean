import VortexSheets.PMCharge
import Mathlib.MeasureTheory.Measure.Support

/-!
# Mass and support of the Prandtl–Munk charge

The absolute density integrates to twice the absolute strength. Its pushforward
to the plane has no atoms. For nonzero strength the closed support includes
the two endpoints, although neither endpoint carries mass.
-/

noncomputable section
namespace VortexSheets
open MeasureTheory Set Filter Real Topology
open scoped ContDiff

private theorem integral_abs_cos_halfturn : (∫ θ in (0 : ℝ)..π, |cos θ|) = 2 := by
  have h : 0 ≤ π / 2 := half_pos pi_pos |>.le
  have h' : π / 2 ≤ π := half_le_self pi_pos.le
  have h₁ : (∫ θ in (0 : ℝ)..π / 2, |cos θ|) = ∫ θ in (0 : ℝ)..π / 2, cos θ := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le h]
    exact fun _ hx => abs_of_nonneg (cos_nonneg_of_neg_pi_div_two_le_of_le
      ((neg_nonpos.mpr h).trans hx.1) hx.2)
  have h₂ : (∫ θ in π / 2..π, |cos θ|) = ∫ θ in π / 2..π, -cos θ := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le h']
    exact fun _ hx => abs_of_nonpos (cos_nonpos_of_pi_div_two_le_of_le hx.1
      (hx.2.trans (le_add_of_nonneg_right h)))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (continuous_cos.abs.intervalIntegrable 0 (π / 2))
    (continuous_cos.abs.intervalIntegrable (π / 2) π),
    h₁, h₂, intervalIntegral.integral_neg, integral_cos, integral_cos, sin_zero, sin_pi_div_two,
    sin_pi]
  norm_num

/-- Multiply the density of strength `|α|` by the sign of the parameter
to compute its absolute integral using the signed change of variables. -/
theorem pmCharge_mass (α : ℝ) : (pmCharge α).mass = 2 * |α| := by
  let s : ℝ → ℝ := fun x => if 0 ≤ x then 1 else -1
  have hsign (x : ℝ) : x * s x = |x| := by
    unfold s
    split
    · rename_i hx
      rw [mul_one, abs_of_nonneg hx]
    · rename_i hx
      rw [mul_neg_one, abs_of_neg (lt_of_not_ge hx)]
  have h (x : ℝ) : |pmDensity α x| = pmDensity |α| x * s x := by
    rw [pmDensity, pmDensity, abs_div, abs_mul, abs_of_nonneg (sqrt_nonneg _),
      div_mul_eq_mul_div, mul_assoc, hsign]
  change (∫ x in Ioo (-1) 1, |pmDensity α x|) = _
  simp_rw [h]
  rw [pm_density_eq, pmEval]
  simp_rw [mul_assoc, hsign]
  rw [intervalIntegral.integral_const_mul, integral_abs_cos_halfturn, mul_comm]

theorem pmCharge_bound (α : ℝ) : C0Bound (pmCharge α).eval (2 * |α|) :=
  pmCharge_mass α ▸ (pmCharge α).bound

instance pmCharge_base_noAtoms (α : ℝ) : NoAtoms (pmCharge α).base :=
  inferInstanceAs (NoAtoms ((volume : Measure ℝ).restrict (Ioo (-1) 1)))

theorem pmCharge_pos_injective (α : ℝ) : Function.Injective (pmCharge α).pos :=
  fun _ _ h => congrArg Prod.fst h

theorem pmCharge_ae_segment (α : ℝ) :
    ∀ᵐ x ∂(pmCharge α).base, (pmCharge α).pos x ∈ Ioo (-1 : ℝ) 1 ×ˢ {(0 : ℝ)} :=
  (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := -1) (b := 1))).mono
    fun _ hx => ⟨hx, rfl⟩

theorem pmCharge_ae_ne (α : ℝ) (p : Plane) :
    ∀ᵐ x ∂(pmCharge α).base, (pmCharge α).pos x ≠ p := by
  rw [ae_iff]
  simp only [not_not]
  apply Set.Subsingleton.measure_zero
  intro x hx y hy
  exact pmCharge_pos_injective α (hx.trans hy.symm)

theorem pmCharge_ae_off_diagonal (α : ℝ) :
    ∀ᵐ z ∂(pmCharge α).base.prod (pmCharge α).base,
      (pmCharge α).pos z.1 ≠ (pmCharge α).pos z.2 := by
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
  · exact (measurableSet_eq_fun ((pmCharge α).posMeas.comp measurable_fst)
      ((pmCharge α).posMeas.comp measurable_snd)).compl
  · exact ae_of_all _ fun x => (pmCharge_ae_ne α ((pmCharge α).pos x)).mono fun _ h => h.symm

/-- The pushforward of the absolute weight to the plane. -/
def pmVariation (α : ℝ) : Measure Plane :=
  ((pmCharge α).base.withDensity (fun x => ENNReal.ofReal |pmDensity α x|)).map (pmCharge α).pos

instance pmVariation_finite (α : ℝ) : IsFiniteMeasure (pmVariation α) := by
  haveI : IsFiniteMeasure ((pmCharge α).base.withDensity (fun x => ENNReal.ofReal |pmDensity α x|)) :=
    isFiniteMeasure_withDensity_ofReal (integrable_pmDensity α).abs.2
  exact Measure.isFiniteMeasure_map _ _

instance pmVariation_noAtoms (α : ℝ) : NoAtoms (pmVariation α) where
  measure_singleton p := by
    rw [pmVariation, Measure.map_apply (pmCharge α).posMeas (measurableSet_singleton p)]
    apply Set.Subsingleton.measure_zero
    intro x hx y hy
    exact pmCharge_pos_injective α ((show (pmCharge α).pos x = p from hx).trans
      (show (pmCharge α).pos y = p from hy).symm)

theorem pmVariation_endpoints_null (α : ℝ) :
    pmVariation α {(-1, 0), (1, 0)} = 0 := by
  exact (Set.Finite.insert _ (Set.finite_singleton _)).measure_zero _

theorem pmVariation_real_univ (α : ℝ) : (pmVariation α).real univ = 2 * |α| := by
  rw [measureReal_def, pmVariation, Measure.map_apply (pmCharge α).posMeas MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← pmCharge_mass, Charge.mass]
  exact (integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ => abs_nonneg _) (pmCharge α).integ.abs.1).symm

theorem pmVariation_ae_segment (α : ℝ) :
    ∀ᵐ p ∂pmVariation α, p ∈ Ioo (-1 : ℝ) 1 ×ˢ {(0 : ℝ)} := by
  unfold pmVariation
  refine (ae_map_iff (pmCharge α).posMeas.aemeasurable ?_).mpr ?_
  · exact measurableSet_Ioo.prod (measurableSet_singleton _)
  · exact (pmCharge_ae_segment α).filter_mono (withDensity_absolutelyContinuous _ _).ae_le

private theorem pm_abs_weight_positive {α : ℝ} (hα : α ≠ 0) :
    ∀ᵐ x ∂(pmCharge α).base, ENNReal.ofReal |pmDensity α x| ≠ 0 := by
  filter_upwards [pmCharge_ae_segment α, pmCharge_ae_ne α (0, 0)] with x hx hne
  have hx₀ : x ≠ 0 := fun h => hne (by rw [h]; rfl)
  have hx₁ : |x| < 1 := abs_lt.mpr hx.1
  have hd := Real.sqrt_pos_of_pos (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one x).mpr hx₁))
  exact ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr (div_ne_zero (mul_ne_zero hα hx₀) hd.ne'))

/-- The open segment carries all of the mass, while the two endpoints
belong to the topological support of every nontrivial sheet. -/
theorem pmVariation_support {α : ℝ} (hα : α ≠ 0) :
    (pmVariation α).support = Icc (-1 : ℝ) 1 ×ˢ {(0 : ℝ)} := by
  refine Subset.antisymm (Measure.support_subset_of_isClosed (isClosed_Icc.prod isClosed_singleton)
    ((pmVariation_ae_segment α).mono fun p hp => ⟨Ioo_subset_Icc_self hp.1, hp.2⟩)) ?_
  have hc : Continuous (pmCharge α).pos := continuous_id.prodMk continuous_const
  have hsub : Ioo (-1 : ℝ) 1 ⊆ (pmCharge α).pos ⁻¹' (pmVariation α).support := by
    rw [Measure.support_eq_forall_isOpen]
    intro x hx U hU ho
    rw [pmVariation, Measure.map_apply (pmCharge α).posMeas ho.measurableSet]
    apply (withDensity_absolutelyContinuous'
      (continuous_abs.measurable.comp (measurable_pmDensity α)).ennreal_ofReal.aemeasurable (pm_abs_weight_positive hα)).pos_mono
    change 0 < ((volume : Measure ℝ).restrict (Ioo (-1) 1)) ((pmCharge α).pos ⁻¹' U)
    rw [Measure.restrict_apply (ho.preimage hc).measurableSet]
    exact ((ho.preimage hc).inter isOpen_Ioo).measure_pos _ ⟨x, hU, hx⟩
  have hclosed := closure_minimal hsub (Measure.isClosed_support.preimage hc)
  rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)] at hclosed
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  change y = 0 at hy
  subst y
  exact hclosed hx

/-- For every smooth compact test the uncut interaction is absolutely
integrable in the product of the original density coordinates. -/
theorem pmCharge_integrable_interaction (α : ℝ) {φ : Plane → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (fun z : ℝ × ℝ => pmDensity α z.1 * pmDensity α z.2 *
      interaction φ (z.1, 0) (z.2, 0)) ((pmCharge α).base.prod (pmCharge α).base) := by
  obtain ⟨_, hLip⟩ := exists_lipschitz_fderiv hφ hc
  exact (pmCharge α).integrable_product (measurable_interaction hφ) (abs_interaction_le hLip)

end VortexSheets
