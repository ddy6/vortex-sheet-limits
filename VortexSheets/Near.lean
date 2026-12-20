import VortexSheets.Heavy
import VortexSheets.Kernel
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Removing the diagonal cutoff in the approximating integrals

The variation measure controls the contribution from each small ball.
When a ball carries too much mass, the gradient is constant there and
the interaction vanishes. The exceptional centers depend only on the
densities and the threshold, so different tests can use the same centers.
-/

noncomputable section
namespace VortexSheets
open Filter Set Topology Metric MeasureTheory
open scoped NNReal ContDiff

/-- The positive measure with density equal to the absolute vorticity. -/
def massMeasure (w : Plane → ℝ) : Measure Plane :=
  volume.withDensity (fun p => ENNReal.ofReal |w p|)

variable {w : Plane → ℝ}

theorem isFiniteMeasure_massMeasure (hi : Integrable w) : IsFiniteMeasure (massMeasure w) :=
  isFiniteMeasure_withDensity_ofReal hi.abs.2

theorem massMeasure_real (hi : Integrable w) {s : Set Plane} (hs : MeasurableSet s) :
    (massMeasure w).real s = ∫ p in s, |w p| := by
  rw [measureReal_def, massMeasure, withDensity_apply _ hs]
  exact (integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ => abs_nonneg _) hi.abs.restrict.1).symm

theorem massMeasure_real_univ (hi : Integrable w) :
    (massMeasure w).real univ = ∫ p, |w p| := by
  rw [massMeasure_real hi MeasurableSet.univ, setIntegral_univ]

section Estimates

variable {B τ : ℝ} {f g : Plane → ℝ}

private theorem weighted_integrable (hi : Integrable w) (hf : Measurable f)
    (h : ∀ q, |f q| ≤ B) : Integrable (fun q => w q * f q) := by
  refine (hi.abs.mul_const B).mono' (hi.1.mul hf.aestronglyMeasurable) (ae_of_all _ fun q => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (h q) (abs_nonneg _)

private theorem weighted_abs_le {μ : Measure Plane} (hi : Integrable w μ)
    (h : ∀ q, |f q| ≤ B) : |∫ q, w q * f q ∂μ| ≤ (∫ q, |w q| ∂μ) * B := by
  rw [← Real.norm_eq_abs, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hi.abs.mul_const B) (ae_of_all _ fun q => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (h q) (abs_nonneg _)

private theorem weighted_outer_integrable {K : Plane → Plane → ℝ}
    (hw : Measurable w) (hi : Integrable w) (hK : Measurable (Function.uncurry K))
    (h : ∀ p q, |K p q| ≤ B) :
    Integrable (fun p => w p * (∫ q, w q * K p q)) := by
  have hjoint : Measurable (Function.uncurry (fun p q => w q * K p q)) :=
    (hw.comp measurable_snd).mul hK
  exact weighted_integrable hi hjoint.stronglyMeasurable.integral_prod_right.measurable
    (fun p => weighted_abs_le hi (h p))

/-- Inner integral estimate for two functions agreeing outside a ball.
A large ball mass is allowed if the functions also agree inside the ball. -/
private theorem inner_error_le (hi : Integrable w) (hB : 0 ≤ B) (hτ : 0 < τ)
    (hf : Integrable (fun q => w q * f q)) (hg : Integrable (fun q => w q * g q))
    (h : ∀ q, |f q - g q| ≤ B) {p : Plane} {d : ℝ}
    (hout : ∀ q ∉ ball p d, f q = g q)
    (hcase : (massMeasure w).real (ball p d) ≤ τ ∨ ∀ q ∈ ball p d, f q = g q) :
    |(∫ q, w q * f q) - (∫ q, w q * g q)| ≤ B * τ := by
  rcases hcase with hsmall | heq
  · rw [← integral_sub hf hg]
    simp_rw [← mul_sub]
    have hzero : ∀ q ∉ ball p d, w q * (f q - g q) = 0 := by
      intro q hq
      rw [hout q hq, sub_self, mul_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, mul_comm B]
    apply (weighted_abs_le hi.restrict h).trans
    rw [← massMeasure_real hi measurableSet_ball]
    exact mul_le_mul_of_nonneg_right hsmall hB
  · have hfg : f = g := funext fun q => (em (q ∈ ball p d)).elim (heq q) (hout q)
    rw [hfg, sub_self, abs_zero]
    exact mul_nonneg hB hτ.le

private theorem outer_error_le {M d : ℝ} {K L : Plane → Plane → ℝ}
    (hw : Measurable w) (hi : Integrable w) (hb : (∫ p, |w p|) ≤ M)
    (hτ : 0 < τ) (hB : 0 ≤ B)
    (hK : Measurable (Function.uncurry K)) (hL : Measurable (Function.uncurry L))
    (hKb : ∀ p q, |K p q| ≤ B) (hLb : ∀ p q, |L p q| ≤ B)
    (h : ∀ p q, |K p q - L p q| ≤ B)
    (hout : ∀ p, ∀ q ∉ ball p d, K p q = L p q)
    (hcase : ∀ p, (massMeasure w).real (ball p d) ≤ τ ∨ ∀ q ∈ ball p d, K p q = L p q) :
    |(∫ p, w p * (∫ q, w q * K p q)) -
      (∫ p, w p * (∫ q, w q * L p q))| ≤ M * (B * τ) := by
  rw [← integral_sub (weighted_outer_integrable hw hi hK hKb)
    (weighted_outer_integrable hw hi hL hLb)]
  simp_rw [← mul_sub]
  refine le_trans (weighted_abs_le hi ?_) (mul_le_mul_of_nonneg_right hb (mul_nonneg hB hτ.le))
  intro p
  have hKm : Measurable (K p) := hK.comp measurable_prodMk_left
  have hLm : Measurable (L p) := hL.comp measurable_prodMk_left
  exact inner_error_le hi hB hτ (weighted_integrable hi hKm (hKb p))
    (weighted_integrable hi hLm (hLb p)) (h p) (hout p) (hcase p)

end Estimates

/-- Cutoff error for one density. On each radius-`d` ball either the total
variation is small or the gradient is constant. -/
theorem near_error_le {M τ d δ : ℝ} {φ : Plane → ℝ} {C : ℝ≥0}
    (hw : Measurable w) (hi : Integrable w) (hb : (∫ p, |w p|) ≤ M)
    (hτ : 0 < τ) (hφ : ContDiff ℝ ∞ φ) (hLip : LipschitzWith C (fderiv ℝ φ))
    (hδ : 0 < δ) (hδd : δ ≤ d)
    (hcase : ∀ p : Plane, (massMeasure w).real (ball p d) ≤ τ ∨
      ∀ q ∈ ball p d, fderiv ℝ φ p = fderiv ℝ φ q) :
    |(∫ p, w p * (∫ q, w q * interaction φ p q)) -
      (∫ p, w p * (∫ q, w q * cutInteraction δ φ p q))| ≤ M * (κ * (C : ℝ) * τ) := by
  refine outer_error_le (d := d) hw hi hb hτ (mul_nonneg κ_nonneg C.coe_nonneg)
    (measurable_interaction hφ) (measurable_cutInteraction δ hφ)
    (abs_interaction_le hLip) (abs_cutInteraction_le δ hLip)
    (abs_interaction_sub_cutInteraction_le δ hLip) ?_ ?_
  · intro p q hq
    exact (cutInteraction_eq hδ φ (hδd.trans (le_of_not_gt (mt mem_ball.mpr hq)))).symm
  · exact fun p => (hcase p).imp_right fun heq q hq =>
      (interaction_eq_zero (heq q hq)).trans (cutInteraction_eq_zero (heq q hq)).symm

/-- Choose the centers before choosing the smooth test. Every sufficiently
small cutoff scale then has the claimed error bound along the ultrafilter. -/
theorem exists_finite_near_control (U : Ultrafilter ℕ) (w : ℕ → Plane → ℝ) {M τ : ℝ}
    (hw : ∀ n, Measurable (w n)) (hi : ∀ n, Integrable (w n))
    (hb : ∀ n, (∫ p, |w n p|) ≤ M) (hτ : 0 < τ) :
    ∃ s : Finset Plane, ∀ (φ : Plane → ℝ) (C : ℝ≥0), ContDiff ℝ ∞ φ →
      HasCompactSupport φ → LipschitzWith C (fderiv ℝ φ) →
      (∀ x ∈ s, ∀ᶠ y in 𝓝 x, fderiv ℝ φ y = fderiv ℝ φ x) →
      ∃ d > 0, ∀ δ : ℝ, 0 < δ → δ ≤ d → ∀ᶠ n in (U : Filter ℕ),
        |(∫ p, w n p * (∫ q, w n q * interaction φ p q)) -
          (∫ p, w n p * (∫ q, w n q * cutInteraction δ φ p q))| ≤ M * (κ * (C : ℝ) * τ) := by
  let ν := fun n => massMeasure (w n)
  haveI : ∀ n, IsFiniteMeasure (ν n) := fun n => isFiniteMeasure_massMeasure (hi n)
  have hmass : ∀ n, (ν n).real univ ≤ M := fun n =>
    (massMeasure_real_univ (hi n)).trans_le (hb n)
  obtain ⟨s, hs⟩ := exists_finite_heavy_centers U ν hmass hτ
  refine ⟨s, fun φ C hφ hc hLip hflat => ?_⟩
  obtain ⟨d, hd, hev⟩ := hs (fderiv ℝ φ) (hc.fderiv ℝ) hflat
  exact ⟨d, hd, fun δ hδ hδd => hev.mono fun n hn =>
    near_error_le (hw n) (hi n) (hb n) hτ hφ hLip hδ hδd hn⟩

end VortexSheets
