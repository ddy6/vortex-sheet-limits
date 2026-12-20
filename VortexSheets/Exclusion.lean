import VortexSheets.WeakLimit
import VortexSheets.PMTests
import VortexSheets.PMCharge

/-!
# Excluding the Prandtl–Munk weak-* limit

The whole-plane stationary transport equation is imposed separately on each
density, in its own frame. A finite set of tests then excludes the singular
signed limit, independently of a classification of straight sheets.
-/

noncomputable section
namespace VortexSheets
open MeasureTheory Set Filter Topology
open scoped ContDiff

/-- Identify each planar column, including both variables of the interaction.
The formula for the interaction agrees even on the diagonal. -/
theorem pm_planar_table (α : ℝ) :
    (fun i => testRow (pmCharge α).eval (pmTest i)) = densityRows α := by
  funext i
  simp only [testRow, pairEval, pmCharge_eval, densityRows]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    simp [pmTest_deriv i (Ioo_subset_Icc_self hx)]
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    simp [pmTest_deriv i (Ioo_subset_Icc_self hx)]
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    simp [pmTest_deriv i (Ioo_subset_Icc_self hx), axisSpin, turn]
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    apply congrArg (fun z : ℝ => pmDensity α x * z)
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    exact congrArg (fun z : ℝ => pmDensity α t * z)
      (pmTest_interaction i (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self ht))

theorem pm_normalization :
    (testRow (pmCharge 2).eval (pmTest .cubeY)).2.2.2 = Real.pi / 4 ∧
    frameDet (densityRows 2 .sq) (densityRows 2 .y) (densityRows 2 .xy)
      (densityRows 2 .cubeY) = -Real.pi ^ 4 / 4 := by
  have h₀ : (pmAxis 2).moment 0 = 0 := pm_zero 2
  have h₁ : (pmAxis 2).moment 1 = 2 * (Real.pi / 2) := pm_first 2
  have hπ := Real.pi_pos.ne'
  constructor
  · rw [show testRow (pmCharge 2).eval (pmTest .cubeY) = densityRows 2 .cubeY from
        congrFun (pm_planar_table 2) .cubeY, densityRows_eq]
    unfold pmRows
    rw [axisRows_cubeY _ _ h₀, h₁]
    dsimp
    field_simp
  · rw [densityRows_det]
    field_simp

variable {α : ℝ} {w : ℕ → Plane → ℝ} {a b Ω : ℕ → ℝ}

/-- No sequence of bounded compactly supported relative equilibria, in
arbitrary moving frames, converges weak-* to this nonzero signed density. -/
theorem no_prandtl_munk_limit (hα : α ≠ 0)
    (he : ∀ n, Equilibrium (w n) (a n) (b n) (Ω n)) :
    ¬ WeakLimit w (pmCharge α).eval := by
  intro hw
  have ht := hw.mem_closure_compatible he pmTest_smooth pmTest_compact
  rw [pm_planar_table] at ht
  exact prandtl_munk_density_separation α hα ht

/-- A formulation using just the planar area integrals and the singular
density integral, for constant-strength patches with arbitrary shapes. -/
theorem no_prandtl_munk_patch_limit (hα : α ≠ 0)
    (s : ℕ → Set Plane) (γ : ℕ → ℝ)
    (hm : ∀ n, MeasurableSet (s n)) (hb : ∀ n, Bornology.IsBounded (s n))
    (he : ∀ n, Stationary ((s n).indicator fun _ => γ n)
      (fun p => (a n, b n) + Ω n • turn p)) :
    ¬ (∀ f : Plane → ℝ, Continuous f → Tendsto f (cocompact Plane) (𝓝 0) →
      Tendsto (fun n => ∫ p, (s n).indicator (fun _ => γ n) p * f p) atTop
        (𝓝 (∫ x in Ioo (-1) 1, pmDensity α x * f (x, 0)))) := by
  intro hw
  exact no_prandtl_munk_limit hα
    (fun n => Equilibrium.of_patch (hm n) (hb n) (γ n) (he n))
    (fun f hf => hw f hf.1 hf.2)

/-- Even convergence only on smooth compact tests requires the total absolute
vorticities to tend to infinity. A bounded subsequence would already suffice
for the weak-* obstruction. -/
theorem prandtl_munk_variation_tendsto_atTop (hα : α ≠ 0)
    (he : ∀ n, Equilibrium (w n) (a n) (b n) (Ω n))
    (hd : ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Tendsto (fun n => ∫ p, w n p * φ p) atTop
        (𝓝 (∫ x in Ioo (-1) 1, pmDensity α x * φ (x, 0)))) :
    Tendsto (fun n => ∫ p, |w n p|) atTop atTop := by
  refine tendsto_atTop.mpr fun M => ?_
  by_contra hn
  obtain ⟨σ, hs, hb⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  apply no_prandtl_munk_limit hα (fun n => he (σ n))
  exact tendsto_isC0_of_tendsto_smooth (fun n => w (σ n))
    (fun n => (he (σ n)).integrable) (pmCharge α).bound
    ⟨M, fun n => (lt_of_not_ge (hb n)).le⟩ (fun φ hφ hc => (hd φ hφ hc).comp hs.tendsto_atTop)

end VortexSheets
