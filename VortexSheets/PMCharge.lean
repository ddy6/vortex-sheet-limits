import VortexSheets.PrandtlMunk
import VortexSheets.ChargeBounds

/-!
# The Prandtl–Munk sheet as a signed planar charge

The parameter measure is Lebesgue measure restricted to the open segment.
The planar position is `(x, 0)`. The singular density is used directly,
with the angle substitution available for computing integrals.
-/

noncomputable section
namespace VortexSheets
open MeasureTheory Set Filter

theorem measurable_pmDensity (α : ℝ) : Measurable (pmDensity α) := by
  unfold pmDensity
  exact (measurable_const.mul measurable_id).div
    (Real.continuous_sqrt.measurable.comp (measurable_const.sub (measurable_id.pow_const 2)))

theorem integrable_pmDensity (α : ℝ) :
    Integrable (pmDensity α) (volume.restrict (Ioo (-1) 1)) := by
  simpa only [mul_one, IntegrableOn] using
    (pm_integrableOn α (continuous_const (y := (1 : ℝ))))

/-- The signed charge of strength `α` on the open horizontal segment. -/
def pmCharge (α : ℝ) : Charge ℝ where
  base := volume.restrict (Ioo (-1) 1)
  sf := inferInstance
  weight := pmDensity α
  meas := measurable_pmDensity α
  integ := integrable_pmDensity α
  pos := fun x => (x, 0)
  posMeas := measurable_id.prodMk measurable_const

theorem pmCharge_eval (α : ℝ) (f : Plane → ℝ) :
    (pmCharge α).eval f = ∫ x in Ioo (-1) 1, pmDensity α x * f (x, 0) :=
  rfl

theorem pmCharge_eval_eq (α : ℝ) (f : Plane → ℝ) :
    (pmCharge α).eval f = pmEval α (fun x => f (x, 0)) :=
  pm_density_eq α _

theorem pmCharge_zero (α : ℝ) : (pmCharge α).eval (fun _ => 1) = 0 := by
  rw [pmCharge_eval_eq]
  simpa only [pow_zero] using pm_zero α

theorem pmCharge_first (α : ℝ) :
    (pmCharge α).eval Prod.fst = α * (Real.pi / 2) := by
  rw [pmCharge_eval_eq]
  simpa only [pow_one] using pm_first α

end VortexSheets
