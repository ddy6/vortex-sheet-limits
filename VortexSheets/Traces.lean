import VortexSheets.Line
import VortexSheets.Rows
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Tangential and normal test data

The two traces can be prescribed independently and the planar interaction
then depends only on the normal derivative. Nothing requires the support of
the line data to be bounded.
-/

noncomputable section
namespace VortexSheets
open MeasureTheory Filter Topology Set Metric
open scoped ContDiff

private def transverse : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

def liftTest (f g : ℝ → ℝ) (p : Plane) : ℝ :=
  (f p.1 + p.2 * g p.1) * transverse p.2

variable {f g : ℝ → ℝ}

theorem liftTest_smooth (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (liftTest f g) :=
  ((hf.comp contDiff_fst).add (contDiff_snd.mul (hg.comp contDiff_fst))).mul
    (transverse.contDiff.comp contDiff_snd)

theorem liftTest_compact (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    HasCompactSupport (liftTest f g) := by
  refine HasCompactSupport.intro
    ((hf.isCompact.union hg.isCompact).prod transverse.hasCompactSupport.isCompact) ?_
  rintro ⟨x, y⟩ h
  change ¬ ((x ∈ tsupport f ∨ x ∈ tsupport g) ∧ y ∈ tsupport (⇑transverse)) at h
  by_cases hy : y ∈ tsupport (⇑transverse)
  · have hfg := not_or.mp (fun hfg => h ⟨hfg, hy⟩)
    simp [liftTest, image_eq_zero_of_notMem_tsupport hfg.1, image_eq_zero_of_notMem_tsupport hfg.2]
  · simp [liftTest, image_eq_zero_of_notMem_tsupport hy]

theorem liftTest_deriv (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : ℝ) (v : Plane) :
    fderiv ℝ (liftTest f g) (x, 0) v = v.1 * deriv f x + v.2 * g x := by
  let line : ℝ → Plane := fun t => (x, 0) + t • v
  have hline : HasDerivAt line v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add (x, 0))
  have hzero : (x, (0 : ℝ)) = line 0 := by simp [line]
  have hD := (Flatten.diff (liftTest_smooth hf hg) (x, 0)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hline hzero
  have hnear : (liftTest f g ∘ line) =ᶠ[𝓝 0]
      fun t => f (x + t * v.1) + t * v.2 * g (x + t * v.1) := by
    have h : Tendsto (fun t : ℝ => t * v.2) (𝓝 0) (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_id (α := ℝ) (x := 𝓝 0)).mul_const v.2
    filter_upwards [(transverse.eventuallyEq_one_of_mem_ball
      (mem_ball_self transverse.rIn_pos)).comp_tendsto h] with t ht
    change transverse (t * v.2) = 1 at ht
    simp [liftTest, line, ht]
  apply hD.unique
  refine HasDerivAt.congr_of_eventuallyEq ?_ hnear
  have ht := hasDerivAt_id' (0 : ℝ)
  have hx := (ht.mul_const v.1).const_add x
  have hfx := (Flatten.diff hf (x + 0 * v.1)).hasDerivAt.comp (0 : ℝ) hx
  have hgx := (Flatten.diff hg (x + 0 * v.1)).hasDerivAt.comp (0 : ℝ) hx
  simpa [Function.comp_def, mul_comm (deriv f x) v.1] using
    hfx.fun_add ((ht.mul_const v.2).mul hgx)

def dividedKernel (g : ℝ → ℝ) (x t : ℝ) : ℝ := κ * ((g x - g t) / (x - t))

theorem liftTest_interaction (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x t : ℝ) :
    interaction (liftTest f g) (x, 0) (t, 0) = dividedKernel g x t := by
  rw [interaction, ContinuousLinearMap.sub_apply, liftTest_deriv hf hg, liftTest_deriv hf hg]
  simp only [turn, radSq, Prod.fst_sub, Prod.snd_sub, sub_zero, neg_zero, zero_mul,
    zero_add, zero_pow (by decide : 2 ≠ 0), add_zero, dividedKernel]
  by_cases he : x = t
  · simp [he]
  have hx := sub_ne_zero.mpr he
  field_simp

namespace LineData
variable {X : Type} [MeasurableSpace X] (l : LineData X)

theorem eval_zero : l.eval (fun _ => 0) = 0 := by simp [eval]

theorem liftTest_row (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    testRow l.charge.eval (liftTest f g) =
      (l.eval (deriv f), l.eval g, l.eval (fun x => x * g x),
       l.eval (fun x => l.eval (dividedKernel g x))) := by
  simp [testRow, pairEval, charge_eval, liftTest_deriv hf hg, turn, liftTest_interaction hf hg]

theorem tangent_row (hf : ContDiff ℝ ∞ f) :
    testRow l.charge.eval (liftTest f (fun _ => 0)) = (l.eval (deriv f), 0, 0, 0) := by
  rw [l.liftTest_row hf contDiff_const]
  have hzero : dividedKernel (fun _ => 0) = fun _ _ => 0 := by funext x t; simp [dividedKernel]
  simp [hzero, eval_zero]

theorem normal_row (hg : ContDiff ℝ ∞ g) :
    testRow l.charge.eval (liftTest (fun _ => 0) g) =
      (0, l.eval g, l.eval (fun x => x * g x), l.eval (fun x => l.eval (dividedKernel g x))) := by
  rw [l.liftTest_row contDiff_const hg]
  simp [← Pi.zero_def]
  exact l.eval_zero

/-- The scalar weak equation of a straight sheet. -/
def Identity (b Ω : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
    l.eval (fun x => l.eval (dividedKernel g x)) = b * l.eval g + Ω * l.eval (fun x => x * g x)

end LineData
end VortexSheets
