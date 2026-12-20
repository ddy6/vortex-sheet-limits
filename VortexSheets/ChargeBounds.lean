import VortexSheets.ChargeLimit
import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# Variation bounds and product representation

Total absolute weight bounds the action on continuous tests vanishing at
infinity. For a bounded measurable kernel, Fubini identifies the iterated
pairing with an integral over the product of the parameter spaces.
-/

noncomputable section
namespace VortexSheets
open MeasureTheory

variable {X : Type} [MeasurableSpace X]

theorem IsC0.exists_abs_le {f : Plane → ℝ} (hf : IsC0 f) : ∃ B, ∀ p, |f p| ≤ B := by
  let g : ZeroAtInftyContinuousMap Plane ℝ := ⟨⟨f, hf.1⟩, hf.2⟩
  exact ⟨‖g.toBCF‖, fun p => g.toBCF.norm_coe_le_norm p⟩

/-- Integrability also holds for an almost everywhere measurable weight. -/
theorem integrable_mul_isC0 {ν : Measure X} {w : X → ℝ} {pos : X → Plane} {f : Plane → ℝ}
    (hi : Integrable w ν) (hp : Measurable pos) (hf : IsC0 f) :
    Integrable (fun x => w x * f (pos x)) ν := by
  obtain ⟨B, hb⟩ := hf.exists_abs_le
  refine (hi.abs.mul_const B).mono' (hi.1.mul (hf.1.measurable.comp hp).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)

private theorem bound_of_integrable {ν : Measure X} {w : X → ℝ} {pos : X → Plane} {M : ℝ}
    (hi : Integrable w ν) (hp : Measurable pos) (hb : (∫ x, |w x| ∂ν) ≤ M) :
    C0Bound (fun f => ∫ x, w x * f (pos x) ∂ν) M := by
  refine ⟨by simp, ?_⟩
  intro f g r hf hg hfg
  rw [← integral_sub (integrable_mul_isC0 hi hp hf) (integrable_mul_isC0 hi hp hg),
    ← Real.norm_eq_abs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb ((abs_nonneg _).trans (hfg 0)))
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hi.abs.mul_const r) (ae_of_all _ fun x => ?_)
  rw [← mul_sub, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hfg _) (abs_nonneg _)

theorem areaEval_bound {w : Plane → ℝ} {M : ℝ} (hi : Integrable w)
    (hb : (∫ p, |w p|) ≤ M) : C0Bound (areaEval w) M :=
  bound_of_integrable hi measurable_id hb

namespace Charge

variable (μ : Charge X) {H : Plane → Plane → ℝ} {B : ℝ}

theorem bound : C0Bound μ.eval μ.mass :=
  bound_of_integrable μ.integ μ.posMeas le_rfl

/-- The product of the absolute weights dominates the product integrand. -/
theorem integrable_product (hm : Measurable (Function.uncurry H)) (hb : ∀ p q, |H p q| ≤ B) :
    Integrable (fun z : X × X => μ.weight z.1 * μ.weight z.2 * H (μ.pos z.1) (μ.pos z.2))
      (μ.base.prod μ.base) := by
  have hj : Measurable (fun z : X × X => H (μ.pos z.1) (μ.pos z.2)) :=
    hm.comp ((μ.posMeas.comp measurable_fst).prodMk (μ.posMeas.comp measurable_snd))
  have hw := (μ.meas.comp (measurable_fst (β := X))).mul (μ.meas.comp measurable_snd)
  refine ((μ.integ.abs.mul_prod μ.integ.abs).mul_const B).mono'
    (hw.mul hj).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hb _ _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

theorem pairEval_eq_integral_prod (hm : Measurable (Function.uncurry H))
    (hb : ∀ p q, |H p q| ≤ B) :
    pairEval μ.eval H =
      ∫ z : X × X, μ.weight z.1 * μ.weight z.2 * H (μ.pos z.1) (μ.pos z.2)
        ∂μ.base.prod μ.base := by
  rw [integral_prod _ (μ.integrable_product hm hb)]
  simp only [pairEval, eval, mul_assoc, integral_const_mul]

end Charge
end VortexSheets
