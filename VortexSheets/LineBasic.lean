import VortexSheets.Line
import VortexSheets.ChargeBounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Integration on a diffuse line

The first coordinate of an axis-supported charge gives the original
evaluator after embedding the line into the plane. A null coordinate fiber
can be omitted in either integral of a pairing.
-/

noncomputable section
namespace VortexSheets
open MeasureTheory Filter Topology Set

variable {X : Type} [MeasurableSpace X]

namespace Charge

variable (μ : Charge X) (haxis : ∀ᵐ x ∂μ.base, (μ.pos x).2 = 0)
  (hdiff : ∀ p : Plane, ∀ᵐ x ∂μ.base, μ.pos x ≠ p)

/-- Project a diffuse axis-supported parametrization onto the first coordinate. -/
def toLineData : LineData X where
  base := μ.base
  sf := μ.sf
  weight := μ.weight
  meas := μ.meas
  integ := μ.integ
  coord := fun x => (μ.pos x).1
  coordMeas := μ.posMeas.fst
  diffuse := by
    intro t
    filter_upwards [haxis, hdiff (t, 0)] with x hx hn
    exact fun ht => hn (Prod.ext ht hx)

/-- Axis projection followed by the standard embedding preserves every integral. -/
theorem toLineData_charge_eval : (μ.toLineData haxis hdiff).charge.eval = μ.eval := by
  funext f
  apply integral_congr_ae
  filter_upwards [haxis] with x hx
  change μ.weight x * f ((μ.pos x).1, 0) = μ.weight x * f (μ.pos x)
  rw [← hx]

end Charge

namespace LineData

/-- Arbitrary integrable weights on an atomless real base measure are allowed. -/
def ofMeasure (ν : Measure ℝ) [SFinite ν] [NoAtoms ν] (w : ℝ → ℝ)
    (hm : Measurable w) (hi : Integrable w ν) : LineData ℝ where
  base := ν
  sf := inferInstance
  weight := w
  meas := hm
  integ := hi
  coord := id
  coordMeas := measurable_id
  diffuse := by
    intro t
    rw [ae_iff]
    simpa only [id_eq, not_not] using (measure_singleton (μ := ν) t)

variable (l : LineData X) {B : ℝ} {f g : ℝ → ℝ} {H : ℝ → ℝ → ℝ}

theorem eval_congr (t : ℝ) (h : ∀ x, x ≠ t → f x = g x) : l.eval f = l.eval g := by
  apply integral_congr_ae
  exact (l.diffuse t).mono fun x hx => congrArg (l.weight x * ·) (h _ hx)

theorem ae_off_diagonal :
    ∀ᵐ z ∂l.base.prod l.base, l.coord z.1 ≠ l.coord z.2 := by
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
  · exact (measurableSet_eq_fun (l.coordMeas.comp measurable_fst)
      (l.coordMeas.comp measurable_snd)).compl
  · exact ae_of_all _ fun x => (l.diffuse (l.coord x)).mono fun _ h => h.symm

theorem integrable (hm : Measurable f) (hb : ∀ t, |f t| ≤ B) :
    Integrable (fun x => l.weight x * f (l.coord x)) l.base :=
  l.charge.integrable (f := fun p => f p.1) (hm.comp measurable_fst) (fun p => hb p.1)

theorem abs_eval_le (hb : ∀ t, |f t| ≤ B) : |l.eval f| ≤ l.charge.mass * B :=
  l.charge.abs_eval_le (f := fun p => f p.1) (fun p => hb p.1)

theorem integrable_product (hm : Measurable (Function.uncurry H)) (hb : ∀ p q, |H p q| ≤ B) :
    Integrable (fun z : X × X => l.weight z.1 * l.weight z.2 * H (l.coord z.1) (l.coord z.2))
      (l.base.prod l.base) :=
  l.charge.integrable_product (H := fun p q => H p.1 q.1)
    (hm.comp (measurable_fst.prodMap measurable_fst)) (fun p q => hb p.1 q.1)

theorem pair_eq_integral_prod (hm : Measurable (Function.uncurry H))
    (hb : ∀ p q, |H p q| ≤ B) :
    l.eval (fun t => l.eval (H t)) =
      ∫ z : X × X, l.weight z.1 * l.weight z.2 * H (l.coord z.1) (l.coord z.2)
        ∂l.base.prod l.base :=
  l.charge.pairEval_eq_integral_prod (H := fun p q => H p.1 q.1)
    (hm.comp (measurable_fst.prodMap measurable_fst)) (fun p q => hb p.1 q.1)

theorem abs_pair_le (hb : ∀ p q, |H p q| ≤ B) :
    |l.eval (fun t => l.eval (H t))| ≤ l.charge.mass ^ 2 * B :=
  l.charge.abs_pairEval_le (H := fun p q => H p.1 q.1) (fun p q => hb p.1 q.1)

variable {ι : Type*} {s : Filter ι} [s.IsCountablyGenerated]

/-- Dominated convergence also allows exceptional coordinate fibers. -/
theorem tendsto_eval_ae {f : ι → ℝ → ℝ} (hm : ∀ n, Measurable (f n))
    (hb : ∀ n p, |f n p| ≤ B)
    (ht : ∀ᵐ x ∂l.base, Tendsto (fun n => f n (l.coord x)) s (𝓝 (g (l.coord x)))) :
    Tendsto (fun n => l.eval (f n)) s (𝓝 (l.eval g)) := by
  unfold eval
  refine tendsto_integral_filter_of_dominated_convergence (fun x => |l.weight x| * B)
    (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
    (l.integ.abs.mul_const B) (ht.mono fun x hx => hx.const_mul _)
  · exact (l.meas.mul ((hm n).comp l.coordMeas)).aestronglyMeasurable
  · exact ae_of_all _ (l.charge.norm_weight_mul_le (f := fun p => f n p.1) (fun p => hb n p.1))

theorem tendsto_eval {f : ι → ℝ → ℝ} (hm : ∀ n, Measurable (f n))
    (hb : ∀ n p, |f n p| ≤ B) (ht : ∀ p, Tendsto (fun n => f n p) s (𝓝 (g p))) :
    Tendsto (fun n => l.eval (f n)) s (𝓝 (l.eval g)) :=
  l.tendsto_eval_ae hm hb (ae_of_all _ fun _ => ht _)

theorem tendsto_pair {H : ι → ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ}
    (hm : ∀ n, Measurable (Function.uncurry (H n))) (hb : ∀ n p q, |H n p q| ≤ B)
    (ht : ∀ p q, Tendsto (fun n => H n p q) s (𝓝 (K p q))) :
    Tendsto (fun n => l.eval (fun t => l.eval (H n t))) s
      (𝓝 (l.eval (fun t => l.eval (K t)))) :=
  l.charge.tendsto_pairEval (H := fun n p q => H n p.1 q.1) (K := fun p q => K p.1 q.1)
    (fun n => (hm n).comp (measurable_fst.prodMap measurable_fst))
    (fun n p q => hb n p.1 q.1) (fun p q => ht p.1 q.1)

end LineData
end VortexSheets
