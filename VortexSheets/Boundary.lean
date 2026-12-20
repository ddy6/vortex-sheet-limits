import VortexSheets.Poisson
import VortexSheets.BranchBasic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Boundary inversion for the upper-half-plane branch

The positive imaginary part of a square root is determined by the modulus
and real part of its square. This real formula remains continuous at the
two branch points. Compactly supported tests therefore allow passage to
the boundary under the integral, with the circulation sign left arbitrary.
-/

noncomputable section
namespace VortexSheets.LineData
open Filter Topology MeasureTheory Real Set Metric

variable {X : Type} [MeasurableSpace X] (l : LineData X)
  {Ω c R : ℝ} {f : ℝ → ℝ}

private def rootHeight (w : ℂ) : ℝ := √((‖w‖ - w.re) / 2)

private theorem continuous_rootHeight : Continuous rootHeight :=
  continuous_sqrt.comp ((continuous_norm.sub Complex.continuous_re).div_const 2)

private theorem rootHeight_sq {z : ℂ} (hz : 0 < z.im) : rootHeight (z ^ 2) = z.im := by
  have h : (‖z ^ 2‖ - (z ^ 2).re) / 2 = z.im ^ 2 := by
    rw [norm_pow, Complex.sq_norm, Complex.normSq_apply, sq z, Complex.mul_re]
    ring
  exact (congrArg Real.sqrt h).trans (Real.sqrt_sq hz.le)

private theorem rootHeight_real (t : ℝ) : rootHeight (t : ℂ) = √(-t) := by
  rw [rootHeight, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs]
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, sub_self, zero_div, Real.sqrt_zero,
      Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr ht)]
  · rw [abs_of_nonpos ht, show (-t - t) / 2 = -t by ring]

/-- Continuous extension of the Poisson density from positive heights. -/
private def boundaryDensity (c Ω R ε t : ℝ) : ℝ :=
  2 * Ω * (rootHeight ((verticalPoint t ε - (c : ℂ))^2 - (R : ℂ)^2) - ε)

private theorem continuous_boundaryDensity (c Ω R : ℝ) :
    Continuous (Function.uncurry (boundaryDensity c Ω R)) := by
  have hv : Continuous (fun p : ℝ × ℝ => verticalPoint p.2 p.1) :=
    (Complex.continuous_ofReal.comp continuous_snd).add
      ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
  exact continuous_const.mul ((continuous_rootHeight.comp
    (((hv.sub continuous_const).pow 2).sub continuous_const)).sub continuous_fst)

private theorem boundaryDensity_zero (c Ω R t : ℝ) :
    boundaryDensity c Ω R 0 t = 2 * Ω * √(R^2 - (t-c)^2) := by
  have h : (verticalPoint t 0 - (c : ℂ))^2 - (R : ℂ)^2 =
      (((t-c)^2 - R^2 : ℝ) : ℂ) := by simp [verticalPoint]
  rw [boundaryDensity, h, rootHeight_real, neg_sub, sub_zero]

private theorem boundaryDensity_pos_height (hΩ : Ω ≠ 0)
    (hs : ∀ z : ℂ, 0 < z.im →
      (l.branch c Ω z)^2 = (z - (c : ℂ))^2 - (R : ℂ)^2 ∧ 0 < (l.branch c Ω z).im)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    boundaryDensity c Ω R ε t = -(l.G (verticalPoint t ε)).im / π := by
  obtain ⟨hsq, him⟩ := hs (verticalPoint t ε) (by simpa using hε)
  have hcast : (2 * π * (Ω : ℂ)) = ((2 * π * Ω : ℝ) : ℂ) := by push_cast; rfl
  rw [boundaryDensity, ← hsq, rootHeight_sq him, branch, Complex.sub_im, Complex.sub_im,
    Complex.ofReal_im, verticalPoint_im, hcast, Complex.div_ofReal_im]
  have hπ := Real.pi_ne_zero
  field_simp
  ring

private theorem continuous_boundary_integral (c Ω R : ℝ)
    (hf : Continuous f) (hc : HasCompactSupport f) :
    Continuous (fun ε => ∫ t, f t * boundaryDensity c Ω R ε t) := by
  refine continuousOn_univ.mp (continuousOn_integral_of_compact_support
    (f := fun ε t => f t * boundaryDensity c Ω R ε t) hc.isCompact ?_ ?_)
  · exact ((hf.comp continuous_snd).mul (continuous_boundaryDensity c Ω R)).continuousOn
  · intro ε t _ ht
    simp only [image_eq_zero_of_notMem_tsupport ht, zero_mul]

/-- The boundary density represents the original signed integral on compact tests. -/
theorem boundary_inversion (hΩ : Ω ≠ 0)
    (hs : ∀ z : ℂ, 0 < z.im →
      (l.branch c Ω z)^2 = (z - (c : ℂ))^2 - (R : ℂ)^2 ∧ 0 < (l.branch c Ω z).im)
    (hf : Continuous f) (hc : HasCompactSupport f) :
    l.eval f = ∫ x : ℝ, 2 * Ω * √(R^2 - (x-c)^2) * f x := by
  have ht : Tendsto (fun ε => ∫ t, f t * boundaryDensity c Ω R ε t)
      (𝓝[>] 0) (𝓝 (l.eval f)) := by
    refine (l.poisson_inversion hf hc).congr' ?_
    have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
    refine hpos.mono fun ε hε => ?_
    simp_rw [l.boundaryDensity_pos_height hΩ hs hε]
    rfl
  have h := tendsto_nhds_unique ht
    (((continuous_boundary_integral c Ω R hf hc).tendsto 0).mono_left nhdsWithin_le_nhds)
  simpa only [boundaryDensity_zero, mul_comm (f _)] using h

/-- Enlarging compact cutoffs preserve the whole semicircle density.
Only the original line integral needs a limiting argument. -/
theorem boundary_inversion_isC0 (hΩ : Ω ≠ 0)
    (hs : ∀ z : ℂ, 0 < z.im →
      (l.branch c Ω z)^2 = (z - (c : ℂ))^2 - (R : ℂ)^2 ∧ 0 < (l.branch c Ω z).im)
    (hf : IsC0 f) :
    l.eval f = ∫ x : ℝ, 2 * Ω * √(R^2 - (x-c)^2) * f x := by
  let b (n : ℕ) : ContDiffBump c :=
    ⟨|R| + n + 1, |R| + n + 2, by positivity, by linarith⟩
  let g (n : ℕ) (x : ℝ) := b n x * f x
  have hg (n : ℕ) : Continuous (g n) := (b n).continuous.mul hf.1
  have hgc (n : ℕ) : HasCompactSupport (g n) := (b n).hasCompactSupport.mul_right (f' := f)
  let F : ZeroAtInftyContinuousMap ℝ ℝ := ⟨⟨f, hf.1⟩, hf.2⟩
  have hbound (n : ℕ) (x : ℝ) : |g n x| ≤ ‖F.toBCF‖ := by
    rw [show g n x = b n x * f x from rfl, abs_mul, abs_of_nonneg (b n).nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) (b n).le_one).trans (F.toBCF.norm_coe_le_norm x)
  have ht (x : ℝ) : Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (dist x c))]
      with n hn
    have hx : x ∈ closedBall c (b n).rIn := by
      change dist x c ≤ |R| + n + 1
      linarith [abs_nonneg R]
    exact ((congrArg (fun a => a * f x) ((b n).one_of_mem_closedBall hx)).trans (one_mul _)).symm
  refine tendsto_nhds_unique (l.tendsto_eval (fun n => (hg n).measurable) hbound ht) ?_
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
  change _ = l.eval (g n)
  rw [l.boundary_inversion hΩ hs (hg n) (hgc n)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : |x - c| ≤ |R|
  · have hmem : x ∈ closedBall c (b n).rIn := by
      change dist x c ≤ |R| + n + 1
      rw [Real.dist_eq]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    simp only [g, (b n).one_of_mem_closedBall hmem, one_mul]
  · have hz := Real.sqrt_eq_zero_of_nonpos
      (sub_nonpos.mpr (sq_le_sq.mpr (le_of_not_ge hx)))
    simp only [hz, mul_zero, zero_mul]

end VortexSheets.LineData
