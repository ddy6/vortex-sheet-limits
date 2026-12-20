import VortexSheets.Axis
import VortexSheets.Moments
import VortexSheets.Frame

/-!
# The Prandtl–Munk obstruction in the space of test integrals

This module proves separation from the closure of all compatible rows, even when
the frame varies. The distinct analytic task of placing the rows of a weak-*
limit of patch equilibria in that closure is not assumed by the theorem below.
-/

noncomputable section
namespace VortexSheets
open MeasureTheory Set Filter
open scoped Topology

/-- On [0,π] the inverse image of a singleton under cosine is a null set. -/
private theorem pm_congr (α t : ℝ) {f g : ℝ → ℝ} (h : ∀ x, x ≠ t → f x = g x) :
    pmEval α f = pmEval α g := by
  have hnull : (volume : Measure ℝ) {θ | θ ∈ Icc 0 Real.pi ∧ Real.cos θ = t} = 0 := by
    apply Set.Subsingleton.measure_zero
    intro u hu v hv
    exact Real.strictAntiOn_cos.injOn hu.1 hv.1 (hu.2.trans hv.2.symm)
  unfold pmEval
  apply intervalIntegral.integral_congr_ae
  rw [ae_iff]
  apply measure_mono_null _ hnull
  intro θ hθ
  simp only [Set.mem_setOf_eq, Set.uIoc_of_le Real.pi_pos.le, _root_.not_imp] at hθ
  refine ⟨⟨hθ.1.1.le, hθ.1.2⟩, ?_⟩
  by_contra hn
  exact hθ.2 (by rw [h _ hn])

private theorem pm_integrable (α : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun θ => α * Real.cos θ * f (Real.cos θ)) volume 0 Real.pi :=
  ((continuous_const.mul Real.continuous_cos).mul
    (hf.comp Real.continuous_cos)).intervalIntegrable _ _

/-- The angular definition of the signed sheet gives an atomless axis integral. -/
def pmAxis (α : ℝ) : AxisIntegral where
  eval := pmEval α
  admissible := Continuous
  const_mem _ := continuous_const
  id_mem := continuous_id
  sq_mem := continuous_id.pow 2
  add_mem hf hg := hf.add hg
  mul_mem := by intro c f hf; exact continuous_const.mul hf
  eval_add := by
    intro f g hf hg
    unfold pmEval
    simp only [mul_add]
    exact intervalIntegral.integral_add (pm_integrable α hf) (pm_integrable α hg)
  eval_mul := by
    intro c f _
    unfold pmEval
    simp only [mul_left_comm (α * Real.cos _) c, intervalIntegral.integral_const_mul]
  eval_congr := pm_congr α

/-- All zero-mass axis integrals with nonzero first moment have this obstruction. -/
theorem zero_mass_separation (L : AxisIntegral) (κ : ℝ) (hκ : κ ≠ 0)
    (h₀ : L.moment 0 = 0) (h₁ : L.moment 1 ≠ 0) :
    axisRows L κ ∉ closure {u : AxisTest → Row | compatible u} := by
  intro h
  have hz := det_zero_of_mem_closure h .sq .y .xy .cubeY
  rw [axisRows_sq L κ h₀, axisRows_y L κ h₀, axisRows_xy L κ h₀,
    axisRows_cubeY L κ h₀, det_at_zero_mass] at hz
  exact mul_ne_zero (neg_ne_zero.mpr hκ) (pow_ne_zero _ h₁) hz

/-- The Euler kernel is normalized with 1/(4π) after symmetrization. -/
def pmRows (α : ℝ) : AxisTest → Row := axisRows (pmAxis α) (1 / (4 * Real.pi))

theorem prandtl_munk_separation (α : ℝ) (hα : α ≠ 0) :
    pmRows α ∉ closure {u : AxisTest → Row | compatible u} :=
  zero_mass_separation (pmAxis α) _ (one_div_ne_zero
    (mul_ne_zero (by norm_num) Real.pi_ne_zero)) (pm_zero α) (pm_first_ne α hα)

/-- There is no convergent sequence of compatible four-test data with this limit.
This is a statement about the integrals, not about weak-* convergence of measures. -/
theorem no_compatible_rows_tendsto_pm (α : ℝ) (hα : α ≠ 0)
    (u : ℕ → AxisTest → Row) (hu : ∀ n, compatible (u n)) :
    ¬ Tendsto u atTop (𝓝 (pmRows α)) := by
  intro h
  exact prandtl_munk_separation α hα (mem_closure_of_tendsto h (Eventually.of_forall hu))

end VortexSheets
