import VortexSheets.Traces
import VortexSheets.LineBasic

/-!
# Removing the compact-support restriction on a line test

Allow smooth bounded tests with bounded slope and bounded product with the
coordinate. The approximations have one common bound on divided differences.
-/

noncomputable section
namespace VortexSheets.LineData
open MeasureTheory Filter Topology
open scoped ContDiff NNReal

private def χ : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

private theorem cutoff_lip : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ, |χ x - χ y| ≤ C * |x-y| := by
  have hχ : ContDiff ℝ ∞ (⇑χ) := χ.contDiff
  obtain ⟨M,hM,h⟩ := Flatten.bound (Flatten.smooth_D hχ).continuous (χ.hasCompactSupport.fderiv ℝ)
  have hl : LipschitzWith ⟨M,hM⟩ (⇑χ) := lipschitzWith_of_nnnorm_fderiv_le
    (Flatten.diff hχ) (fun x => NNReal.coe_le_coe.mp (h x))
  exact ⟨M,hM,fun x y => by simpa [Real.norm_eq_abs] using hl.norm_sub_le x y⟩

private theorem abs_divided_le {f : ℝ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hl : ∀ x y, |f x - f y| ≤ C * |x-y|) (x y : ℝ) :
    |dividedKernel f x y| ≤ κ * C := by
  by_cases h : x = y
  · simpa [h, dividedKernel] using mul_nonneg κ_nonneg hc
  rw [dividedKernel, abs_mul, abs_of_nonneg κ_nonneg, abs_div]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h))).mpr
    (hl x y)) κ_nonneg

theorem Identity.extend {X : Type} [MeasurableSpace X] {l : LineData X} {b Ω : ℝ}
    (h : l.Identity b Ω) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {B D L : ℝ}
    (hb : ∀ x, |g x| ≤ B) (hd : ∀ x, |x * g x| ≤ D)
    (hl : ∀ x y, |g x - g y| ≤ L * |x-y|) :
    l.eval (fun x => l.eval (dividedKernel g x)) = b * l.eval g + Ω * l.eval (fun x => x * g x) := by
  let a (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
  let f (n : ℕ) (x : ℝ) := χ (a n * x) * g x
  have ha (n : ℕ) : 0 < a n := by unfold a; positivity
  have ha' (n : ℕ) : a n ≤ 1 := by
    unfold a
    exact div_le_one_of_le₀ (by simp) (by positivity)
  have hs (n : ℕ) : ContDiff ℝ ∞ (f n) :=
    (χ.contDiff.comp (contDiff_const.mul contDiff_id)).mul hg
  have hc (n : ℕ) : HasCompactSupport (f n) :=
    (χ.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft₀ (a n) (ha n).ne')).mul_right
      (f' := g)
  have ht (x : ℝ) : Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
    have h₀ : Tendsto (fun n => a n * x) atTop (𝓝 0) := by
      simpa only [zero_mul] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const x
    have hχ : χ 0 = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)
    simpa only [hχ, one_mul] using ((χ.continuous.tendsto 0).comp h₀).mul_const (g x)
  have hmul (v x : ℝ) : |χ x * v| ≤ |v| := by
    rw [abs_mul, abs_of_nonneg χ.nonneg]
    exact mul_le_of_le_one_left (abs_nonneg _) χ.le_one
  have ht₁ := l.tendsto_eval (fun n => (hs n).continuous.measurable)
    (fun n x => (hmul _ _).trans (hb x)) ht
  have ht₂ : Tendsto (fun n => l.eval (fun x => x * f n x)) atTop
      (𝓝 (l.eval (fun x => x * g x))) := by
    refine l.tendsto_eval (fun n => measurable_id.mul (hs n).continuous.measurable)
      (B := D) (fun n x => ?_) (fun x => (ht x).const_mul _)
    rw [show x * f n x = χ (a n*x) * (x * g x) by unfold f; ring]
    exact (hmul _ _).trans (hd _)
  obtain ⟨C, hC, hχ⟩ := cutoff_lip
  have hB := (abs_nonneg _).trans (hb 0)
  have hL : 0 ≤ L := by simpa using (abs_nonneg _).trans (hl 1 0)
  have hlip (n : ℕ) (x y : ℝ) : |f n x - f n y| ≤ (L + B*C) * |x-y| := by
    have hc' : |χ (a n*x) - χ (a n*y)| ≤ C * |x-y| := by
      refine (hχ _ _).trans (mul_le_mul_of_nonneg_left ?_ hC)
      rw [← mul_sub, abs_mul, abs_of_pos (ha n)]
      exact mul_le_of_le_one_left (abs_nonneg _) (ha' n)
    rw [show f n x - f n y =
        χ (a n*x) * (g x - g y) + g y * (χ (a n*x) - χ (a n*y)) by unfold f; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (g y), add_mul, mul_assoc B]
    exact add_le_add ((hmul _ _).trans (hl x y))
      (mul_le_mul (hb y) hc' (abs_nonneg _) hB)
  have ht₃ : Tendsto (fun n => l.eval (fun x => l.eval (dividedKernel (f n) x)))
      atTop (𝓝 (l.eval (fun x => l.eval (dividedKernel g x)))) := by
    refine l.tendsto_pair (fun n => ?_)
      (fun n => abs_divided_le (add_nonneg hL (mul_nonneg hB hC)) (hlip n)) ?_
    · exact measurable_const.mul ((((hs n).continuous.measurable.comp measurable_fst).sub
        ((hs n).continuous.measurable.comp measurable_snd)).div (measurable_fst.sub measurable_snd))
    · intro x y
      exact (((ht x).sub (ht y)).div_const _).const_mul _
  exact tendsto_nhds_unique ht₃ (((ht₁.const_mul b).add (ht₂.const_mul Ω)).congr
    (fun n => (h (f n) (hs n) (hc n)).symm))

end VortexSheets.LineData
