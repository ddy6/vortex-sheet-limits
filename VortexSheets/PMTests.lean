import VortexSheets.Axis
import VortexSheets.Rows
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.DeriveFintype

/-!
# Compact planar tests for the Prandtl–Munk sheet

One cutoff is constant on a neighborhood of the closed segment, including
both endpoints. Along every line through a point of the sheet, the original
polynomial expansion computes the derivative of the compact test.
-/

noncomputable section
namespace VortexSheets
open Filter Topology Metric
open scoped ContDiff

deriving instance Fintype for AxisTest

private def pmCutoff : ContDiffBump (0 : Plane) :=
  ⟨2, 3, by norm_num, by norm_num⟩

/-- A compactly supported planar realization of each axis polynomial. -/
def pmTest (i : AxisTest) (p : Plane) : ℝ := pmCutoff p * i.value p.1 p.2

theorem pmTest_smooth (i : AxisTest) : ContDiff ℝ ∞ (pmTest i) := by
  refine pmCutoff.contDiff.mul (g := fun p : Plane => i.value p.1 p.2) ?_
  cases i with
  | sq => exact (contDiff_fst.pow 2).div_const 2
  | y => exact contDiff_snd
  | xy => exact contDiff_fst.mul contDiff_snd
  | cubeY => exact (contDiff_fst.pow 3).mul contDiff_snd

theorem pmTest_compact (i : AxisTest) : HasCompactSupport (pmTest i) :=
  pmCutoff.hasCompactSupport.mul_right (f' := fun p : Plane => i.value p.1 p.2)

theorem pmTest_eq_near (i : AxisTest) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    pmTest i =ᶠ[𝓝 (x, (0 : ℝ))] fun p : Plane => i.value p.1 p.2 := by
  have h : (x, (0 : ℝ)) ∈ ball (0 : Plane) pmCutoff.rIn := by
    rw [mem_ball, dist_zero_right, Prod.norm_mk, Real.norm_eq_abs, norm_zero]
    exact lt_of_le_of_lt (max_le (abs_le.mpr hx) zero_le_one) (by norm_num [pmCutoff])
  filter_upwards [pmCutoff.eventuallyEq_one_of_mem_ball h] with p hp
  simp only [pmTest, hp, Pi.one_apply, one_mul]

/-- Differentiate the exact axis expansion in an arbitrary direction. -/
theorem pmTest_deriv (i : AxisTest) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (v : Plane) :
    fderiv ℝ (pmTest i) (x, 0) v = v.1 * i.dx x + v.2 * i.dy x := by
  let line : ℝ → Plane := fun t => (x, 0) + t • v
  have hline : HasDerivAt line v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add (x, 0))
  have hzero : (x, (0 : ℝ)) = line 0 := by simp [line]
  have hD := (Flatten.diff (pmTest_smooth i) (x, 0)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hline hzero
  have hpoly : (pmTest i ∘ line) =ᶠ[𝓝 0] fun t => i.value (x + t * v.1) (t * v.2) := by
    have ht : Tendsto line (𝓝 0) (𝓝 (x, (0 : ℝ))) := hzero.symm ▸ hline.continuousAt
    simpa [Function.comp_def, line] using (pmTest_eq_near i hx).comp_tendsto ht
  apply hD.unique
  refine HasDerivAt.congr_of_eventuallyEq ?_ hpoly
  obtain ⟨a, b, c, h⟩ := i.expansion x v.1 v.2
  simp_rw [h]
  have ht := hasDerivAt_id' (0 : ℝ)
  have h₁ := (ht.mul_const (v.1 * i.dx x + v.2 * i.dy x)).const_add (i.value x 0)
  simpa using (((h₁.fun_add ((ht.pow 2).mul_const a)).fun_add
    ((ht.pow 3).mul_const b)).fun_add ((ht.pow 4).mul_const c))

/-- The symmetrized planar kernel restricts to the original axis kernel.
This identity also covers the diagonal by the common zero convention. -/
theorem pmTest_interaction (i : AxisTest) {x t : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    interaction (pmTest i) (x, 0) (t, 0) = axisKernel κ i x t := by
  rw [interaction, ContinuousLinearMap.sub_apply, pmTest_deriv i hx, pmTest_deriv i ht]
  simp only [turn, radSq, axisKernel, Prod.fst_sub, Prod.snd_sub, mul_sub]
  ring

end VortexSheets
