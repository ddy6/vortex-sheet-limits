import VortexSheets.Transform

/-!
# Estimates for the transform on the upper half-plane
-/

noncomputable section
namespace VortexSheets.LineData
open MeasureTheory Filter Topology

variable {X : Type} [MeasurableSpace X] (l : LineData X)
  {f : ℝ → ℂ} {B : ℝ} {z w : ℂ}

theorem sub_real_ne (hz : 0 < z.im) (x : ℝ) : z - (x : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  exact hz.ne' this

theorem norm_resolvent_le (hz : 0 < z.im) (x : ℝ) : ‖resolvent z x‖ ≤ z.im⁻¹ := by
  rw [resolvent, norm_inv]
  apply inv_anti₀ hz
  simpa [abs_of_pos hz] using Complex.abs_im_le_norm (z - (x : ℂ))

theorem measurable_resolvent (z : ℂ) : Measurable (resolvent z) :=
  (measurable_const.sub Complex.continuous_ofReal.measurable).inv

theorem integrable_complex (hm : Measurable f) (hb : ∀ x, ‖f x‖ ≤ B) :
    Integrable (fun x => l.weight x • f (l.coord x)) l.base := by
  refine (l.integ.abs.mul_const B).mono'
    (l.meas.smul (hm.comp l.coordMeas)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)

theorem norm_cEval_le (hb : ∀ x, ‖f x‖ ≤ B) : ‖l.cEval f‖ ≤ l.charge.mass * B := by
  change ‖∫ x, l.weight x • f (l.coord x) ∂l.base‖ ≤ (∫ x, |l.weight x| ∂l.base) * B
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (l.integ.abs.mul_const _) (ae_of_all _ fun x => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)

theorem integrable_resolvent (hz : 0 < z.im) :
    Integrable (fun x => l.weight x • resolvent z (l.coord x)) l.base :=
  l.integrable_complex (measurable_resolvent z) (norm_resolvent_le hz)

theorem norm_G_le (hz : 0 < z.im) : ‖l.G z‖ ≤ l.charge.mass * z.im⁻¹ :=
  l.norm_cEval_le (norm_resolvent_le hz)

theorem resolvent_sub {x t : ℝ} (hz : 0 < z.im) :
    resolvent z x - resolvent z t = ((x : ℂ) - t) * (resolvent z x * resolvent z t) := by
  unfold resolvent
  have h₁ := sub_real_ne hz x
  have h₂ := sub_real_ne hz t
  field_simp
  ring

theorem norm_G_sub_le (hz : 0 < z.im) (hw : 0 < w.im) :
    ‖l.G z - l.G w‖ ≤ l.charge.mass * (‖z - w‖ * (z.im⁻¹ * w.im⁻¹)) := by
  have he : l.G z - l.G w = l.cEval (fun x => resolvent z x - resolvent w x) := by
    unfold G cEval
    rw [← integral_sub (l.integrable_resolvent hz) (l.integrable_resolvent hw)]
    simp only [smul_sub]
  rw [he]
  refine l.norm_cEval_le fun x => ?_
  have h : resolvent z x - resolvent w x =
      (w - z) * (resolvent z x * resolvent w x) := by
    unfold resolvent
    have h₁ := sub_real_ne hz x
    have h₂ := sub_real_ne hw x
    field_simp
    ring
  rw [h, norm_mul, norm_mul, norm_sub_rev]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (norm_resolvent_le hz x) (norm_resolvent_le hw x)
      (norm_nonneg _) (inv_nonneg.mpr hz.le)) (norm_nonneg _)

end VortexSheets.LineData
