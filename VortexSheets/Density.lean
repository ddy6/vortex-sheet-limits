import VortexSheets.Moments
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The singular density on the open segment

The angular formula for the sheet is the actual density integral. We use the
one-dimensional area formula on the closed angle interval, discarding its
two endpoints only after the change of variables.
-/

noncomputable section
namespace VortexSheets
open MeasureTheory Set Real

def pmDensity (α x : ℝ) : ℝ := α * x / √(1 - x ^ 2)

private theorem cos_jacobian (θ : ℝ) (_ : θ ∈ Icc 0 π) :
    HasDerivWithinAt cos (-sin θ) (Icc 0 π) θ :=
  (hasDerivAt_cos θ).hasDerivWithinAt

private theorem cancel_jacobian (α : ℝ) (f : ℝ → ℝ) :
    EqOn (fun θ => |(-sin θ)| • (pmDensity α (cos θ) * f (cos θ)))
      (fun θ => α * cos θ * f (cos θ)) (Ioo 0 π) := by
  intro θ h
  have hs := sin_pos_of_pos_of_lt_pi h.1 h.2
  simp only [pmDensity, smul_eq_mul, abs_neg, abs_of_pos hs,
    ← sin_eq_sqrt_one_sub_cos_sq h.1.le h.2.le, ← mul_assoc,
    mul_div_cancel₀ _ hs.ne']

/-- In particular the density has finite absolute integral (take f = 1). -/
theorem pm_integrableOn (α : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn (fun x => pmDensity α x * f x) (Ioo (-1) 1) := by
  rw [← integrableOn_Icc_iff_integrableOn_Ioo, ← bijOn_cos.image_eq,
    integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Icc cos_jacobian injOn_cos,
    integrableOn_Icc_iff_integrableOn_Ioo, integrableOn_congr_fun
      (cancel_jacobian α f) measurableSet_Ioo]
  exact ((continuous_const.mul continuous_cos).mul
    (hf.comp continuous_cos)).integrableOn_Icc.mono_set Ioo_subset_Icc_self

/-- No continuity restriction on f is necessary for this identity of
Bochner integrals. Integrability for continuous tests is proved separately. -/
theorem pm_density_eq (α : ℝ) (f : ℝ → ℝ) :
    (∫ x in Ioo (-1) 1, pmDensity α x * f x) = pmEval α f := by
  rw [← integral_Icc_eq_integral_Ioo, ← bijOn_cos.image_eq,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Icc cos_jacobian injOn_cos,
    integral_Icc_eq_integral_Ioo, pmEval, intervalIntegral.integral_of_le pi_pos.le,
    integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo (cancel_jacobian α f)

end VortexSheets
