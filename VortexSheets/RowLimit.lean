import VortexSheets.Rows
import VortexSheets.ChargeLimit
import VortexSheets.KernelCut

/-!
# Fixed-charge limits of test rows

A common compact set for the modified gradients bounds the rotational vector
field on the region where it matters. A common gradient Lipschitz constant
bounds the interactions even for pairs arbitrarily close to the diagonal.
These two estimates allow dominated convergence for a fixed signed charge.
-/

noncomputable section
namespace VortexSheets
open Filter Topology
open scoped NNReal ContDiff

variable {X : Type} [MeasurableSpace X] {φ : Plane → ℝ} {ψ : ℕ → Plane → ℝ}
  {K : Set Plane} {C : ℝ≥0}

/-- The linear integrands are continuous with compact support even for an
unbounded continuous vector field, such as infinitesimal rotation. -/
theorem isC0_linear (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {V : Plane → Plane} (hV : Continuous V) : IsC0 (fun p => fderiv ℝ φ p (V p)) := by
  refine IsC0.of_hasCompactSupport ((Flatten.smooth_D hφ).continuous.clm_apply hV)
    (HasCompactSupport.intro hc.isCompact ?_)
  intro p hp
  rw [fderiv_of_notMem_tsupport ℝ hp, ContinuousLinearMap.zero_apply]

private theorem uniform_linear_bound (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hK : IsCompact K) (hs : ∀ n, tsupport (fderiv ℝ (ψ n)) ⊆ K)
    (he : ∀ n p, ‖fderiv ℝ (ψ n) p - fderiv ℝ φ p‖ ≤ 1 / ((n : ℝ) + 1))
    {V : Plane → Plane} (hV : Continuous V) :
    ∃ B : ℝ, ∀ n p, |fderiv ℝ (ψ n) p (V p)| ≤ B := by
  obtain ⟨M, hM, hbound⟩ := Flatten.bound (Flatten.smooth_D hφ).continuous (hc.fderiv ℝ)
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn hV.continuousOn
  refine ⟨(1 + M) * max R 0, fun n p => ?_⟩
  by_cases hp : p ∈ K
  · have herr : 1 / ((n : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity : (0 : ℝ) < n + 1)).mpr (le_add_of_nonneg_left (by positivity))
    have hd : ‖fderiv ℝ (ψ n) p‖ ≤ 1 + M :=
      (norm_le_norm_sub_add _ (fderiv ℝ φ p)).trans (add_le_add ((he n p).trans herr) (hbound p))
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ (ψ n) p).le_opNorm _).trans
      (mul_le_mul hd ((hR p hp).trans (le_max_left _ _)) (norm_nonneg _) (by positivity))
  · have hz : p ∉ tsupport (fderiv ℝ (ψ n)) := fun h => hp (hs n h)
    rw [image_eq_zero_of_notMem_tsupport hz, ContinuousLinearMap.zero_apply, abs_zero]
    positivity

private theorem tendsto_derivative
    (he : ∀ n p, ‖fderiv ℝ (ψ n) p - fderiv ℝ φ p‖ ≤ 1 / ((n : ℝ) + 1))
    (p : Plane) :
    Tendsto (fun n => fderiv ℝ (ψ n) p) atTop (𝓝 (fderiv ℝ φ p)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
    (fun _ => norm_nonneg _) (fun n => he n p))

/-- Cutoff removal for the fixed target works on every pair, including the
diagonal. This limit uses the single charge's variation, with no uniform
small-ball hypothesis. -/
theorem tendsto_pairEval_cut (μ : Charge X) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Tendsto (fun δ => pairEval μ.eval (cutInteraction δ φ)) (𝓝[>] 0)
      (𝓝 (pairEval μ.eval (interaction φ))) := by
  obtain ⟨C, hLip⟩ := exists_lipschitz_fderiv hφ hc
  exact μ.tendsto_pairEval (H := fun δ => cutInteraction δ φ) (K := interaction φ)
    (fun δ => measurable_cutInteraction δ hφ) (fun δ => abs_cutInteraction_le δ hLip)
    (tendsto_cutInteraction φ)

/-- All four entries converge on the fixed charge as the tests are flattened
on a varying finite set. Only the gradient and its support enter the bounds. -/
theorem tendsto_testRow (μ : Charge X) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hψ : ∀ n, ContDiff ℝ ∞ (ψ n)) (hK : IsCompact K)
    (hs : ∀ n, tsupport (fderiv ℝ (ψ n)) ⊆ K)
    (hl : ∀ n, LipschitzWith C (fderiv ℝ (ψ n)))
    (he : ∀ n p, ‖fderiv ℝ (ψ n) p - fderiv ℝ φ p‖ ≤ 1 / ((n : ℝ) + 1)) :
    Tendsto (fun n => testRow μ.eval (ψ n)) atTop (𝓝 (testRow μ.eval φ)) := by
  have hd := tendsto_derivative he
  have linear : ∀ V : Plane → Plane, Continuous V →
      Tendsto (fun n => μ.eval (fun p => fderiv ℝ (ψ n) p (V p))) atTop
        (𝓝 (μ.eval (fun p => fderiv ℝ φ p (V p)))) := by
    intro V hV
    obtain ⟨B, hb⟩ := uniform_linear_bound hφ hc hK hs he hV
    refine μ.tendsto_eval (f := fun n p => fderiv ℝ (ψ n) p (V p))
      (g := fun p => fderiv ℝ φ p (V p))
      (fun n => ((Flatten.smooth_D (hψ n)).continuous.clm_apply hV).measurable) hb ?_
    intro p
    exact (((ContinuousLinearMap.apply ℝ ℝ) (V p)).continuous.tendsto _).comp (hd p)
  have hpair : Tendsto (fun n => pairEval μ.eval (interaction (ψ n))) atTop
      (𝓝 (pairEval μ.eval (interaction φ))) :=
    μ.tendsto_pairEval (H := fun n => interaction (ψ n)) (K := interaction φ)
      (fun n => measurable_interaction (hψ n)) (fun n => abs_interaction_le (hl n))
      (tendsto_interaction hd)
  exact (linear (fun _ => (1, 0)) continuous_const).prodMk_nhds
    ((linear (fun _ => (0, 1)) continuous_const).prodMk_nhds
      ((linear turn continuous_turn).prodMk_nhds hpair))

end VortexSheets
