import VortexSheets.LineBasic
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Detecting nonzero diffuse line data by smooth tests

A sliding interval produces compact primitives of differences of translates.
For a prescribed zero of an affine factor, a regularized reciprocal recovers
the original test away from its single exceptional fiber.
-/

noncomputable section
namespace VortexSheets.LineData
open MeasureTheory Filter Topology Set Metric
open scoped ContDiff

variable {X : Type} [MeasurableSpace X] {l : LineData X} {h : ℝ → ℝ}

theorem integrable_compact (l : LineData X) (hh : Continuous h) (hc : HasCompactSupport h) :
    Integrable (fun x => l.weight x * h (l.coord x)) l.base := by
  obtain ⟨B, hb⟩ := hh.abs.bddAbove_range_of_hasCompactSupport hc.abs
  exact l.integrable hh.measurable (B := B) (fun t => hb (mem_range_self t))

/-- Approximate the detecting test smoothly, with a cutoff equal to one
on the original compact support. -/
theorem Nonzero.exists_smooth (hl : l.Nonzero) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ l.eval h ≠ 0 := by
  obtain ⟨f, hf, hfc, hne⟩ := hl
  obtain ⟨ε, hε, hsmall⟩ := exists_pos_mul_lt (abs_pos.mpr hne) l.charge.mass
  obtain ⟨g, hg, hclose⟩ :=
    (hfc.uniformContinuous_of_continuous hf).exists_contDiff_dist_le hε
  obtain ⟨r, hr, hrK⟩ := hfc.isCompact.isBounded.subset_closedBall_lt 0 0
  let b : ContDiffBump (0 : ℝ) := ⟨r, r + 1, hr, lt_add_one r⟩
  let h : ℝ → ℝ := fun t => b t * g t
  have hc : HasCompactSupport h := b.hasCompactSupport.mul_right (f' := g)
  have hh : ContDiff ℝ ∞ h := b.contDiff.mul hg
  refine ⟨h, hh, hc, fun hz => ?_⟩
  have hdiff (x : ℝ) : |f x - h x| ≤ ε := by
    have hbf : b x * f x = f x := by
      by_cases hx : x ∈ tsupport f
      · rw [b.one_of_mem_closedBall (hrK hx), one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
    change |f x - b x * g x| ≤ ε
    rw [← hbf, ← mul_sub, abs_mul, abs_of_nonneg b.nonneg]
    refine (mul_le_of_le_one_left (abs_nonneg _) b.le_one).trans ?_
    rw [← Real.dist_eq, dist_comm]
    exact (hclose x).le
  have hsub : l.eval (fun x => f x - h x) = l.eval f := by
    conv_rhs => rw [← sub_zero (l.eval f), ← hz]
    unfold eval
    simp_rw [mul_sub]
    exact integral_sub (l.integrable_compact hf hfc) (l.integrable_compact hh.continuous hc)
  exact (lt_irrefl _ <| (l.abs_eval_le (f := fun x => f x - h x) hdiff).trans_lt
    (by rwa [hsub]))

/-- For each shift the difference of the test and its translate has a smooth
compact primitive, obtained by integrating over the moving interval. -/
private theorem sliding_primitive (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) (a : ℝ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      deriv f = fun x => h x - h (x + a) := by
  let F : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, h t
  have hF (x : ℝ) : HasDerivAt F (h x) x :=
    intervalIntegral.integral_hasDerivAt_right (hh.continuous.intervalIntegrable _ _)
      (hh.continuous.stronglyMeasurableAtFilter _ _) hh.continuous.continuousAt
  let f : ℝ → ℝ := fun x => F x - F (x + a)
  have hf (x : ℝ) : HasDerivAt f (h x - h (x + a)) x := by
    simpa only [mul_one] using
      (hF x).sub ((hF (x + a)).comp x ((hasDerivAt_id' x).add_const a))
  have hd : deriv f = fun x => h x - h (x + a) := funext fun x => (hf x).deriv
  refine ⟨f, contDiff_infty_iff_deriv.mpr ⟨fun x => (hf x).differentiableAt, ?_⟩, ?_, hd⟩
  · rw [hd]
    exact hh.sub (hh.comp (contDiff_id.add contDiff_const))
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall 0).mp hc.isCompact.isBounded
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (R + |a|)) fun x hx => ?_
  have hzero : (∫ t in x + a..x, h t) = 0 := by
    have heq : EqOn h (fun _ => 0) (uIcc (x + a) x) := by
      intro t ht
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have hb : |t| ≤ R := by simpa [mem_closedBall, Real.dist_eq] using hR hmem
      have hd' : |x - t| ≤ |a| := by simpa using abs_sub_right_of_mem_uIcc ht
      apply hx
      rw [mem_closedBall, Real.dist_eq, add_comm R]
      exact (abs_sub_le x t 0).trans (add_le_add hd' (by simpa using hb))
    rw [intervalIntegral.integral_congr heq]
    simp
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hh.continuous.intervalIntegrable 0 (x + a)) (hh.continuous.intervalIntegrable (x + a) x)
  rw [hzero, add_zero] at hadd
  exact sub_eq_zero.mpr hadd.symm

theorem Nonzero.exists_deriv (hl : l.Nonzero) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ l.eval (deriv f) ≠ 0 := by
  obtain ⟨h, hh, hc, hne⟩ := hl.exists_smooth
  obtain ⟨B, hb⟩ := hh.continuous.abs.bddAbove_range_of_hasCompactSupport hc.abs
  have hb' (x : ℝ) : |h x| ≤ B := hb (mem_range_self x)
  have ht : Tendsto (fun a : ℝ => l.eval (fun x => h x - h (x + a))) atTop (𝓝 (l.eval h)) := by
    refine l.tendsto_eval (B := B + B)
      (fun a => hh.continuous.measurable.sub
        (hh.continuous.measurable.comp (measurable_id.add measurable_const))) ?_ ?_
    · intro a x
      exact (abs_sub _ _).trans (add_le_add (hb' _) (hb' _))
    · intro x
      have hz : Tendsto (fun a : ℝ => h (x + a)) atTop (𝓝 0) :=
        hc.is_zero_at_infty.comp
          ((tendsto_atTop_add_const_left atTop x tendsto_id).mono_right atTop_le_cocompact)
      simpa only [sub_zero] using (tendsto_const_nhds (x := h x)).sub hz
  obtain ⟨a, ha⟩ := (ht.eventually_ne hne).exists
  obtain ⟨f, hf, hfc, hd⟩ := sliding_primitive hh hc a
  exact ⟨f, hf, hfc, by rwa [hd]⟩

/-- A prescribed zero can be imposed on a detecting test because its
coordinate fiber is null. -/
theorem Nonzero.exists_mul_sub (hl : l.Nonzero) (d : ℝ) :
    ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ HasCompactSupport k ∧
      l.eval (fun x => (x - d) * k x) ≠ 0 := by
  obtain ⟨h, hh, hc, hne⟩ := hl.exists_smooth
  obtain ⟨B, hb⟩ := hh.continuous.abs.bddAbove_range_of_hasCompactSupport hc.abs
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  let k : ℕ → ℝ → ℝ := fun n x => h x * ((x - d) / ((x - d)^2 + r n))
  have hk (n : ℕ) : ContDiff ℝ ∞ (k n) := by
    have h₁ : ContDiff ℝ ∞ (fun x : ℝ => x - d) := contDiff_id.sub contDiff_const
    exact hh.mul (h₁.div ((h₁.pow 2).add contDiff_const)
      (fun x => (add_pos_of_nonneg_of_pos (sq_nonneg _) (hr n)).ne'))
  have heq (n : ℕ) (x : ℝ) :
      (x - d) * k n x = h x * ((x - d)^2 / ((x - d)^2 + r n)) := by unfold k; ring
  have ht : Tendsto (fun n => l.eval (fun x => (x - d) * k n x)) atTop (𝓝 (l.eval h)) := by
    refine l.tendsto_eval_ae (B := B)
      (fun n => (measurable_id.sub measurable_const).mul (hk n).continuous.measurable) ?_ ?_
    · intro n x
      have hp := add_pos_of_nonneg_of_pos (sq_nonneg (x - d)) (hr n)
      rw [heq, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) hp.le)]
      refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (hb (mem_range_self x))
      exact (div_le_one hp).mpr (le_add_of_nonneg_right (hr n).le)
    · refine (l.diffuse d).mono fun y hy => ?_
      simp_rw [heq]
      have hsq : (l.coord y - d)^2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hy)
      have hlim : Tendsto (fun n => (l.coord y - d)^2 + r n) atTop
          (𝓝 ((l.coord y - d)^2)) := by
        simpa only [add_zero] using
          (tendsto_const_nhds (x := (l.coord y - d)^2)).add tendsto_one_div_add_atTop_nhds_zero_nat
      have hratio : Tendsto (fun n => (l.coord y - d)^2 / ((l.coord y - d)^2 + r n))
          atTop (𝓝 ((l.coord y - d)^2 / (l.coord y - d)^2)) :=
        tendsto_const_nhds.div hlim hsq
      rw [div_self hsq] at hratio
      simpa only [mul_one] using (tendsto_const_nhds (x := h (l.coord y))).mul hratio
  obtain ⟨n, hn⟩ := (ht.eventually_ne hne).exists
  exact ⟨k n, hk n, hc.mul_right (f' := fun x => (x - d) / ((x - d)^2 + r n)), hn⟩

end VortexSheets.LineData
