import VortexSheets.Kernel
import VortexSheets.Product
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Signed planar integrals

A charge integrates a real weight over a parameter space and evaluates tests
at the corresponding points of the plane. This includes both area densities
and parametrized sheets.
-/

noncomputable section
namespace VortexSheets
open MeasureTheory

/-- An integrable signed weight and a measurable parametrization of the plane. -/
structure Charge (X : Type) [MeasurableSpace X] where
  base : Measure X
  sf : SFinite base
  weight : X → ℝ
  meas : Measurable weight
  integ : Integrable weight base
  pos : X → Plane
  posMeas : Measurable pos

attribute [instance] Charge.sf

/-- Pair a planar test with the signed weight. -/
def Charge.eval {X : Type} [MeasurableSpace X] (μ : Charge X) (f : Plane → ℝ) : ℝ :=
  ∫ x, μ.weight x * f (μ.pos x) ∂μ.base

/-- Total absolute weight, an upper bound on the variation after parametrization. -/
def Charge.mass {X : Type} [MeasurableSpace X] (μ : Charge X) : ℝ :=
  ∫ x, |μ.weight x| ∂μ.base

/-- Pair a planar test with an area density. -/
def areaEval (w : Plane → ℝ) (f : Plane → ℝ) : ℝ :=
  ∫ p, w p * f p

/-- Iterate the same integral in both variables. -/
def pairEval (L : (Plane → ℝ) → ℝ) (H : Plane → Plane → ℝ) : ℝ :=
  L (fun p => L (H p))

end VortexSheets
