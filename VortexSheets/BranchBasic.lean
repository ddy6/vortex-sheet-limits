import VortexSheets.TransformBounds

/-!
# The square-root branch supplied by the Cauchy transform

At a positive distance above the real axis the transform is Lipschitz.
It tends to zero uniformly as the height increases. Both facts follow
from the resolvent bounds for the original finite signed weight.
-/

noncomputable section
namespace VortexSheets.LineData
open MeasureTheory Filter Topology Set

variable {X : Type} [MeasurableSpace X] (l : LineData X) {z w : ℂ} {r : ℝ}

/-- The candidate square root obtained by completing the quadratic. -/
def branch (c Ω : ℝ) (z : ℂ) : ℂ :=
  (z - (c : ℂ)) - l.G z / (2 * Real.pi * (Ω : ℂ))

def verticalPoint (x y : ℝ) : ℂ := (x : ℂ) + y * Complex.I

@[simp] theorem verticalPoint_re (x y : ℝ) : (verticalPoint x y).re = x := by
  simp [verticalPoint]

@[simp] theorem verticalPoint_im (x y : ℝ) : (verticalPoint x y).im = y := by
  simp [verticalPoint]

@[simp] theorem verticalPoint_re_im (z : ℂ) : verticalPoint z.re z.im = z :=
  Complex.re_add_im z

theorem continuous_verticalPoint (x : ℝ) : Continuous (verticalPoint x) :=
  continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

theorem continuousAt_G (hz : 0 < z.im) : ContinuousAt l.G z := by
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have he : ∀ᶠ w : ℂ in 𝓝 z, 0 < w.im :=
    Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (he.mono fun w hw => l.norm_G_sub_le hw hz) ?_
  have hc : ContinuousAt
      (fun w : ℂ => l.charge.mass * (‖w - z‖ * (w.im⁻¹ * z.im⁻¹))) z :=
    continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).norm.mul
      ((Complex.continuous_im.continuousAt.inv₀ hz.ne').mul continuousAt_const))
  simpa using hc.tendsto

theorem continuousAt_branch (c Ω : ℝ) (hz : 0 < z.im) : ContinuousAt (l.branch c Ω) z :=
  (continuousAt_id.sub continuousAt_const).sub ((l.continuousAt_G hz).div_const _)

theorem exists_high_small_G (x y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : ℝ, y < Y ∧ ‖l.G (verticalPoint x Y)‖ < ε := by
  obtain ⟨Y, hY⟩ := exists_gt (max (max y 0) (l.charge.mass / ε))
  have hY₀ : 0 < Y := (le_max_right y _).trans_lt ((le_max_left _ _).trans_lt hY)
  refine ⟨Y, (le_max_left y _).trans_lt ((le_max_left _ _).trans_lt hY),
    (l.norm_G_le (show 0 < (verticalPoint x Y).im by simpa using hY₀)).trans_lt ?_⟩
  rw [verticalPoint_im, ← div_eq_mul_inv, div_lt_comm₀ hY₀ hε]
  exact (le_max_right _ _).trans_lt hY

/-- On the closed half-plane above any positive height the candidate root
has a finite Lipschitz bound. -/
theorem branch_lipschitz_above (c Ω : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, ∀ z w : ℂ, r ≤ z.im → r ≤ w.im →
      ‖l.branch c Ω z - l.branch c Ω w‖ ≤ C * ‖z - w‖ := by
  let d : ℂ := 2 * Real.pi * (Ω : ℂ)
  have hm : 0 ≤ l.charge.mass := integral_nonneg fun _ => abs_nonneg _
  refine ⟨1 + l.charge.mass * (r⁻¹ * r⁻¹) / ‖d‖, ?_⟩
  intro z w hz hw
  have hg : ‖l.G z - l.G w‖ ≤ l.charge.mass * (‖z - w‖ * (r⁻¹ * r⁻¹)) := by
    refine (l.norm_G_sub_le (hr.trans_le hz) (hr.trans_le hw)).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul (inv_anti₀ hr hz) (inv_anti₀ hr hw)
        (inv_nonneg.mpr (hr.trans_le hw).le) (inv_nonneg.mpr hr.le)) (norm_nonneg _)) hm
  change ‖(z - c - l.G z / d) - (w - c - l.G w / d)‖ ≤ _
  rw [sub_sub_sub_comm, sub_sub_sub_cancel_right, ← sub_div]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div]
  refine (add_le_add_left (div_le_div_of_nonneg_right hg (norm_nonneg d)) _).trans ?_
  exact le_of_eq (by ring)

end VortexSheets.LineData
