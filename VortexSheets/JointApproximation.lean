import VortexSheets.Approximation
import VortexSheets.Transport

/-!
# Simultaneous approximation with uniform bounds

Choose one compact set and one Lipschitz bound for the entire finite
family before the target, sequence or tolerance is specified.
-/

noncomputable section
namespace VortexSheets
open MeasureTheory Filter Topology Set Metric
open scoped ContDiff NNReal

/-- Theorem 3, including joint bounds. The product norm on rows is the maximum
of the four component norms. The two uniform errors sum to at most ε / 2.
The equation holds for any actual equilibrium frame at the index in question. -/
theorem joint_approximation {ι : Type*} [Finite ι] {φ : ι → Plane → ℝ}
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hc : ∀ i, HasCompactSupport (φ i)) :
    ∃ (K : Set Plane) (C : ℝ≥0), IsCompact K ∧
      ∀ {X : Type} [MeasurableSpace X] (μ : Charge X) (w : ℕ → Plane → ℝ),
        WeakLimit w μ.eval → (∀ n, Measurable (w n)) → (∀ n, Integrable (w n)) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ ψ : ι → Plane → ℝ, ∀ i,
          ContDiff ℝ ∞ (ψ i) ∧ HasCompactSupport (ψ i) ∧ tsupport (ψ i) ⊆ K ∧
          LipschitzWith C (fderiv ℝ (ψ i)) ∧
          (∀ x, ‖ψ i x - φ i x‖ ≤ ε / 4) ∧
          (∀ x, ‖fderiv ℝ (ψ i) x - fderiv ℝ (φ i) x‖ ≤ ε / 4) ∧
          dist (testRow (areaEval (w n)) (ψ i)) (testRow μ.eval (φ i)) < ε ∧
          ∀ a b Ω : ℝ, Equilibrium (w n) a b Ω →
            SolvesRow a b Ω (testRow (areaEval (w n)) (ψ i)) := by
  classical
  letI := Fintype.ofFinite ι
  choose K C hK happrox using fun i => exists_controlled_approximation (hφ i) (hc i)
  refine ⟨⋃ i, K i, Finset.univ.sup C, isCompact_iUnion hK, ?_⟩
  intro X _ μ w hw hm hi ε hε
  have hall := eventually_all.mpr fun i => happrox i μ w hw hm hi ε hε
  filter_upwards [hall] with n hn
  choose ψ hs hk hsub hlip hv hd hr using hn
  refine ⟨ψ, fun i => ⟨hs i, hk i, (hsub i).trans (subset_iUnion K i),
    LipschitzWith.weaken (hlip i) (Finset.le_sup (f := C) (Finset.mem_univ i)), hv i, hd i,
    hr i, fun _ _ _ he => he.symm (hs i) (hk i)⟩⟩

end VortexSheets
