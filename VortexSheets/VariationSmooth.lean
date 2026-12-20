import VortexSheets.Product
import VortexSheets.Variation
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

/-!
# Smooth tests and weak-* convergence

A continuous planar test vanishing at infinity can be uniformly approximated
by smooth compactly supported tests. Uniform variation makes the approximation
error small along the entire sequence.
-/

noncomputable section
namespace VortexSheets
open Filter MeasureTheory Topology
open scoped ContDiff

/-- First approximate uniformly by a smooth function, then cut off where
both zero and the approximant are close to the given test. -/
theorem IsC0.exists_smooth_approx {f : (ℝ × ℝ) → ℝ} (hf : IsC0 f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : (ℝ × ℝ) → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∀ p, dist (f p) (g p) < ε := by
  obtain ⟨g, hg, hclose⟩ :=
    (hf.1.uniformContinuous_of_tendsto_cocompact hf.2).exists_contDiff_dist_le hε
  obtain ⟨K, hK, htail⟩ := mem_cocompact.mp (Metric.tendsto_nhds.mp hf.2 ε hε)
  obtain ⟨r, hr, hrK⟩ := hK.isBounded.subset_closedBall_lt 0 0
  let b : ContDiffBump (0 : ℝ × ℝ) := ⟨r, r + 1, hr, lt_add_one r⟩
  refine ⟨fun p => b p * g p, b.contDiff.mul hg, b.hasCompactSupport.mul_right, fun p => ?_⟩
  change dist (f p) (b p * g p) < ε
  rw [dist_comm]
  by_cases hp : p ∈ K
  · rw [b.one_of_mem_closedBall (hrK hp), one_mul]
    exact hclose p
  · have hz : (0 : ℝ) ∈ Metric.ball (f p) ε := by
      rw [Metric.mem_ball, dist_comm]
      exact htail hp
    have h := (convex_ball (f p) ε) (Metric.mem_ball.mpr (hclose p)) hz
      (b.nonneg' p) (sub_nonneg.mpr b.le_one) (add_sub_cancel _ _)
    simpa only [smul_eq_mul, mul_zero, add_zero, Metric.mem_ball] using h

/-- Convergence on smooth compactly supported tests extends to `C₀`
when the sequence and the proposed limit have uniform norm bounds. -/
theorem tendsto_isC0_of_tendsto_smooth_of_bound
    {F : ℕ → ((ℝ × ℝ) → ℝ) → ℝ} {L : ((ℝ × ℝ) → ℝ) → ℝ} {M C : ℝ}
    (hb : ∀ n, C0Bound (F n) M) (hL : C0Bound L C)
    (h : ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Tendsto (fun n => F n φ) atTop (𝓝 (L φ))) :
    ∀ f, IsC0 f → Tendsto (fun n => F n f) atTop (𝓝 (L f)) := by
  intro f hf
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨r, hr, hsmall⟩ := exists_pos_mul_lt hε (M + C + 1)
  obtain ⟨g, hg, hgc, hclose⟩ := hf.exists_smooth_approx hr
  have hg₀ := IsC0.of_hasCompactSupport hg.continuous hgc
  have h₁ := hL.dist_le hf hg₀ (fun p => (hclose p).le)
  refine (Metric.tendsto_nhds.mp (h g hg hgc) r hr).mono fun n hn => ?_
  have h₂ := (hb n).dist_le hf hg₀ (fun p => (hclose p).le)
  refine lt_of_le_of_lt (dist_triangle4_right _ _ (F n g) (L g)) ?_
  linarith only [h₁, h₂, hn, hsmall]


/-- Distributional convergence with uniformly bounded total variation
implies weak-* convergence to a functional bounded on `C₀`. -/
theorem tendsto_isC0_of_tendsto_smooth (w : ℕ → (ℝ × ℝ) → ℝ)
    (hw : ∀ n, Integrable (w n)) {L : ((ℝ × ℝ) → ℝ) → ℝ} {C : ℝ} (hL : C0Bound L C)
    (hb : ∃ M : ℝ, ∀ n, (∫ p, |w n p|) ≤ M)
    (h : ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Tendsto (fun n => ∫ p, w n p * φ p) atTop (𝓝 (L φ))) :
    ∀ f, IsC0 f → Tendsto (fun n => ∫ p, w n p * f p) atTop (𝓝 (L f)) := by
  obtain ⟨M, hM⟩ := hb
  refine tendsto_isC0_of_tendsto_smooth_of_bound
    (F := fun n f => ∫ p, w n p * f p) (M := M) (fun n => ?_) hL h
  refine ⟨by simp, ?_⟩
  intro f g r hf hg hfg
  let u : ZeroAtInftyContinuousMap (ℝ × ℝ) ℝ := ⟨⟨f, hf.1⟩, hf.2⟩
  let v : ZeroAtInftyContinuousMap (ℝ × ℝ) ℝ := ⟨⟨g, hg.1⟩, hg.2⟩
  have hdist : dist u.toBCF v.toBCF ≤ r :=
    BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr fun p => by
      rw [Real.dist_eq]
      exact hfg p
  rw [← Real.dist_eq]
  exact ((densityFunctional (hw n)).dist_le_opNorm u v).trans
    (mul_le_mul ((norm_densityFunctional (hw n)).le.trans (hM n)) hdist dist_nonneg
      ((integral_nonneg fun _ => abs_nonneg _).trans (hM n)))

/-- For a bounded target functional the weak-* hypothesis is equivalent to
convergence against smooth compactly supported tests plus a uniform L¹ bound. -/
theorem tendsto_isC0_iff_tendsto_smooth_and_uniform_variation (w : ℕ → (ℝ × ℝ) → ℝ)
    (hw : ∀ n, Integrable (w n)) {L : ((ℝ × ℝ) → ℝ) → ℝ} {C : ℝ} (hL : C0Bound L C) :
    (∀ f, IsC0 f → Tendsto (fun n => ∫ p, w n p * f p) atTop (𝓝 (L f))) ↔
    (∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Tendsto (fun n => ∫ p, w n p * φ p) atTop (𝓝 (L φ))) ∧
      ∃ M : ℝ, ∀ n, (∫ p, |w n p|) ≤ M := by
  constructor
  · intro h
    refine ⟨fun φ hφ hc => h φ (IsC0.of_hasCompactSupport hφ.continuous hc), ?_⟩
    exact uniform_variation_of_tendsto w hw fun f hf hf₀ => ⟨L f, h f ⟨hf, hf₀⟩⟩
  · rintro ⟨h, hb⟩
    exact tendsto_isC0_of_tendsto_smooth w hw hL hb h

end VortexSheets
