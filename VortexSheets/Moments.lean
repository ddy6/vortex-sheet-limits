import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Moments of the Prandtl–Munk sheet

The substitution `x = cos θ` writes the signed moments as interval integrals.
-/

noncomputable section

namespace VortexSheets

/-- Evaluate a test function against the Prandtl–Munk sheet of strength `α`. -/
def pmEval (α : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, α * Real.cos θ * f (Real.cos θ)

theorem pm_zero (α : ℝ) : pmEval α (fun x => x ^ 0) = 0 := by
  simp only [pmEval, pow_zero, mul_one, intervalIntegral.integral_const_mul, integral_cos,
    Real.sin_pi, Real.sin_zero, sub_self, mul_zero]

theorem pm_first (α : ℝ) : pmEval α (fun x => x ^ 1) = α * (Real.pi / 2) := by
  calc
    pmEval α (fun x => x ^ 1) = ∫ θ in (0 : ℝ)..Real.pi, α * Real.cos θ ^ 2 := by
      simp only [pmEval, pow_one, pow_two, mul_assoc]
    _ = α * (Real.pi / 2) := by
      simp only [intervalIntegral.integral_const_mul, integral_cos_sq, Real.sin_pi, Real.sin_zero,
        mul_zero, sub_self, zero_add, sub_zero]

theorem pm_first_ne (α : ℝ) (hα : α ≠ 0) : pmEval α (fun x => x ^ 1) ≠ 0 := by
  rw [pm_first]
  exact mul_ne_zero hα (div_pos Real.pi_pos zero_lt_two).ne'

end VortexSheets
