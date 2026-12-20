import VortexSheets.Charge
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Domination and convergence of signed planar integrals

A uniform bound on a kernel gives an integrable majorant in each variable.
Applying dominated convergence twice handles the moving tests and diagonal
cutoffs, even for a signed weight.
-/

noncomputable section
namespace VortexSheets.Charge

open Filter MeasureTheory Topology

variable {X : Type} [MeasurableSpace X] (μ : Charge X)
  {B : ℝ} {f : Plane → ℝ} {H : Plane → Plane → ℝ}

theorem mass_nonneg : 0 ≤ μ.mass :=
  integral_nonneg fun _ => abs_nonneg _

theorem norm_weight_mul_le (hb : ∀ p, |f p| ≤ B) (x : X) :
    ‖μ.weight x * f (μ.pos x)‖ ≤ |μ.weight x| * B := by
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)

theorem integrable (hm : Measurable f) (hb : ∀ p, |f p| ≤ B) :
    Integrable (fun x => μ.weight x * f (μ.pos x)) μ.base :=
  (μ.integ.abs.mul_const B).mono' (μ.meas.mul (hm.comp μ.posMeas)).aestronglyMeasurable
    (ae_of_all _ (μ.norm_weight_mul_le hb))

theorem abs_eval_le (hb : ∀ p, |f p| ≤ B) : |μ.eval f| ≤ μ.mass * B := by
  rw [eval, mass, ← Real.norm_eq_abs, ← integral_mul_const]
  exact norm_integral_le_of_norm_le (μ.integ.abs.mul_const B)
    (ae_of_all _ (μ.norm_weight_mul_le hb))

theorem measurable_eval_slices (hm : Measurable (Function.uncurry H)) :
    Measurable (fun p => μ.eval (H p)) := by
  have hjoint : Measurable (Function.uncurry (fun p x => μ.weight x * H p (μ.pos x))) :=
    (μ.meas.comp measurable_snd).mul
      (hm.comp (measurable_fst.prodMk (μ.posMeas.comp measurable_snd)))
  exact hjoint.stronglyMeasurable.integral_prod_right.measurable

theorem integrable_outer (hm : Measurable (Function.uncurry H)) (hb : ∀ p q, |H p q| ≤ B) :
    Integrable (fun x => μ.weight x * μ.eval (H (μ.pos x))) μ.base :=
  μ.integrable (μ.measurable_eval_slices hm) (fun p => μ.abs_eval_le (hb p))

theorem abs_pairEval_le (hb : ∀ p q, |H p q| ≤ B) :
    |pairEval μ.eval H| ≤ μ.mass ^ 2 * B := by
  rw [sq, mul_assoc]
  exact μ.abs_eval_le fun p => μ.abs_eval_le (hb p)

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]

/-- Pointwise convergence of bounded tests passes through a fixed charge. -/
theorem tendsto_eval {f : ι → Plane → ℝ} {g : Plane → ℝ}
    (hm : ∀ n, Measurable (f n)) (hb : ∀ n p, |f n p| ≤ B)
    (ht : ∀ p, Tendsto (fun n => f n p) l (𝓝 (g p))) :
    Tendsto (fun n => μ.eval (f n)) l (𝓝 (μ.eval g)) := by
  unfold eval
  refine tendsto_integral_filter_of_dominated_convergence (fun x => |μ.weight x| * B)
    (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
    (μ.integ.abs.mul_const B) (ae_of_all _ fun x => ?_)
  · exact (μ.meas.mul ((hm n).comp μ.posMeas)).aestronglyMeasurable
  · exact ae_of_all _ (μ.norm_weight_mul_le (hb n))
  · exact (ht (μ.pos x)).const_mul _

/-- Pointwise convergence of uniformly bounded measurable kernels passes
through both integrals. The diagonal is included in the pointwise hypothesis. -/
theorem tendsto_pairEval {H : ι → Plane → Plane → ℝ} {K : Plane → Plane → ℝ}
    (hm : ∀ n, Measurable (Function.uncurry (H n))) (hb : ∀ n p q, |H n p q| ≤ B)
    (ht : ∀ p q, Tendsto (fun n => H n p q) l (𝓝 (K p q))) :
    Tendsto (fun n => pairEval μ.eval (H n)) l (𝓝 (pairEval μ.eval K)) := by
  refine μ.tendsto_eval (fun n => μ.measurable_eval_slices (hm n))
    (fun n p => μ.abs_eval_le (hb n p)) (fun p => ?_)
  exact μ.tendsto_eval (fun n => (hm n).comp measurable_prodMk_left) (fun n => hb n p) (ht p)

end VortexSheets.Charge
