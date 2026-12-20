import VortexSheets.Density
import VortexSheets.Obstruction

/-!
# The explicit four-test separation theorem

The target is defined directly by the singular density on the open segment.
The closure is in the space of four tuples of four real numbers. No assertion
about weak-* continuity of the singular kernel is built into the statement.
-/

noncomputable section
namespace VortexSheets
open MeasureTheory Set Filter
open scoped Topology

/-- The test table of the Prandtl–Munk sheet, with the kernel zero on the diagonal. -/
def densityRows (α : ℝ) (φ : AxisTest) : Row :=
  (∫ x in Ioo (-1) 1, pmDensity α x * φ.dx x,
   ∫ x in Ioo (-1) 1, pmDensity α x * φ.dy x,
   ∫ x in Ioo (-1) 1, pmDensity α x * axisSpin φ x,
   ∫ x in Ioo (-1) 1, pmDensity α x *
     (∫ t in Ioo (-1) 1, pmDensity α t * axisKernel (1 / (4 * Real.pi)) φ x t))

theorem densityRows_eq (α : ℝ) : densityRows α = pmRows α := by
  funext φ
  simp only [densityRows, pmRows, axisRows, pmAxis, pm_density_eq]

/-- The angular parameterization gives the determinant for the original density. -/
theorem densityRows_det (α : ℝ) :
    frameDet (densityRows α .sq) (densityRows α .y)
      (densityRows α .xy) (densityRows α .cubeY) =
      -(1 / (4 * Real.pi)) * (α * (Real.pi / 2)) ^ 5 := by
  have h₀ : (pmAxis α).moment 0 = 0 := pm_zero α
  have h₁ : (pmAxis α).moment 1 = α * (Real.pi / 2) := pm_first α
  rw [densityRows_eq]
  unfold pmRows
  rw [axisRows_sq _ _ h₀, axisRows_y _ _ h₀, axisRows_xy _ _ h₀, axisRows_cubeY _ _ h₀,
    det_at_zero_mass, h₁]

/-- No approximating family of compatible test tables can accumulate at the
Prandtl–Munk table. Approximants need not use the same frame as one another. -/
theorem prandtl_munk_density_separation (α : ℝ) (hα : α ≠ 0) :
    densityRows α ∉ closure {u : AxisTest → Row | compatible u} := by
  rw [densityRows_eq]
  exact prandtl_munk_separation α hα

end VortexSheets
