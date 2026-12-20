import VortexSheets.TransportBase
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod

/-!
# Absolute integrability of the Biot–Savart transport term

In dimension two the radial volume factor cancels the inverse norm.
On the support of the vorticity only a bounded set of differences is used,
so the singular factor can be cut off at a finite outer radius.
-/

noncomputable section
namespace VortexSheets
open MeasureTheory Set Metric
open scoped ContDiff

local instance : (volume : Measure Plane).IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure ℝ).prod volume : Measure Plane).IsAddHaarMeasure

/-- Radial integration in the product norm, with an arbitrary outer radius. -/
theorem integrableOn_inv_norm_plane (R : ℝ) :
    IntegrableOn (fun z : Plane => ‖z‖⁻¹) (closedBall 0 R) := by
  rw [← integrable_indicator_iff measurableSet_closedBall]
  let f : ℝ → ℝ := fun r => if r ≤ R then r⁻¹ else 0
  have h : Integrable (fun z : Plane => f ‖z‖) := by
    rw [integrable_fun_norm_addHaar (volume : Measure Plane) (f := f)]
    have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc 0 R) :=
      integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    refine (hc.integrable_indicator measurableSet_Icc).integrableOn.congr_fun ?_ measurableSet_Ioi
    intro r hr
    have hr' : 0 < r := hr
    simp [f, Plane, Module.finrank_prod, Set.indicator, hr'.le, hr'.ne', mul_ite]
  refine h.congr (ae_of_all _ fun z => ?_)
  simp [f, Set.indicator]

theorem integrableOn_biotSavartKernel (R : ℝ) :
    IntegrableOn biotSavartKernel (closedBall 0 R) :=
  ((integrableOn_inv_norm_plane R).const_mul (2 * κ)).mono'
    measurable_biotSavartKernel.aestronglyMeasurable (ae_of_all _ norm_biotSavartKernel_le)

variable {w φ : Plane → ℝ} {a b Ω : ℝ}

/-- The velocity integral exists at every point, including points of the patch. -/
theorem Equilibrium.integrable_velocity (h : Equilibrium w a b Ω) (p : Plane) :
    Integrable (fun q => w q • biotSavartKernel (p - q)) := by
  obtain ⟨R, hR⟩ := h.compact.isCompact.isBounded.subset_closedBall p
  obtain ⟨M, hM⟩ := h.bounded
  have hK := (integrableOn_biotSavartKernel R).integrable_indicator measurableSet_closedBall
  have hw : MemLp w ⊤ volume := memLp_top_of_bound h.measurable.aestronglyMeasurable M
    (ae_of_all _ hM)
  refine ((hK.comp_sub_right p).neg.smul_of_top_right hw).congr (ae_of_all _ fun q => ?_)
  change w q • (-(closedBall 0 R).indicator biotSavartKernel (q - p)) = _
  by_cases hq : q ∈ tsupport w
  · have hmem : q - p ∈ closedBall (0 : Plane) R := by
      rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]
      exact hR hq
    rw [indicator_of_mem hmem, ← biotSavartKernel_neg, neg_sub]
  · simp [image_eq_zero_of_notMem_tsupport hq]

/-- Unsymmetrized density in the double integral, with the derivative at `p`. -/
def transportIntegrand (w φ : Plane → ℝ) (p q : Plane) : ℝ :=
  w p * (fderiv ℝ φ p (w q • biotSavartKernel (p - q)))

theorem measurable_transportIntegrand (hw : Measurable w) (hφ : ContDiff ℝ ∞ φ) :
    Measurable (Function.uncurry (transportIntegrand w φ)) := by
  have hd : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have hn : Continuous (fun z : Plane × Plane =>
      fderiv ℝ φ z.1 (turn (z.1 - z.2))) :=
    (hd.comp continuous_fst).clm_apply (continuous_turn.comp (continuous_fst.sub continuous_snd))
  change Measurable (fun z : Plane × Plane => transportIntegrand w φ z.1 z.2)
  simp only [transportIntegrand, biotSavartKernel, map_smul, smul_eq_mul]
  exact (hw.comp measurable_fst).mul ((hw.comp measurable_snd).mul
    ((measurable_const.div (continuous_radSq.comp
      (continuous_fst.sub continuous_snd)).measurable).mul hn.measurable))

/-- A shear of the product measure separates the integrable singular factor
from the second vorticity. The first vorticity and the gradient are bounded. -/
theorem Equilibrium.integrable_transport (h : Equilibrium w a b Ω)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (Function.uncurry (transportIntegrand w φ)) (volume.prod volume) := by
  obtain ⟨M, hM⟩ := h.bounded
  obtain ⟨D, hD⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hφ.continuous_fderiv (by simp))
  obtain ⟨R, hR⟩ := h.compact.isCompact.isBounded.subset_closedBall 0
  have hK := (integrableOn_biotSavartKernel (R + R)).integrable_indicator measurableSet_closedBall
  have hi := hK.norm.mul_prod h.integrable.norm
  have hi' := ((measurePreserving_sub_prod volume volume).integrable_comp hi.1).mpr hi
  refine (hi'.const_mul (M * D)).mono' (measurable_transportIntegrand h.measurable hφ
    |>.aestronglyMeasurable) (ae_of_all _ ?_)
  rintro ⟨p, q⟩
  change ‖transportIntegrand w φ p q‖ ≤ M * D *
    (‖(closedBall 0 (R + R)).indicator biotSavartKernel (p - q)‖ * ‖w q‖)
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM p)
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD p)
  by_cases hp : p ∈ tsupport w
  · by_cases hq : q ∈ tsupport w
    · have hmem : p - q ∈ closedBall 0 (R + R) := by
        rw [mem_closedBall, dist_zero_right]
        exact (norm_sub_le p q).trans (add_le_add
          (by simpa using hR hp) (by simpa using hR hq))
      rw [indicator_of_mem hmem, transportIntegrand, norm_mul, Real.norm_eq_abs (w p)]
      refine (mul_le_mul (hM p) ((fderiv ℝ φ p).le_opNorm _) (norm_nonneg _) hM₀).trans ?_
      rw [norm_smul, mul_comm ‖w q‖, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hD p) hM₀)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    · simp [transportIntegrand, image_eq_zero_of_notMem_tsupport hq]
  · rw [transportIntegrand, image_eq_zero_of_notMem_tsupport hp, zero_mul, norm_zero]
    positivity

end VortexSheets
