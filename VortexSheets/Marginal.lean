import VortexSheets.Ellipse
import VortexSheets.Rows
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The horizontal marginal of a collapsing ellipse

Vertical rescaling turns the patch integral into an integral over a fixed
round disk. The Jacobian cancels the changing patch strength. In the limit
the length of the vertical chord gives the semicircle density.
-/

noncomputable section
namespace VortexSheets
open Filter Topology MeasureTheory Set

variable {c R e : ℝ}

/-- Vertical scaling about the horizontal axis. -/
def verticalScale (s : ℝ) (p : Plane) : Plane := (p.1, s * p.2)

theorem continuous_verticalScale (s : ℝ) : Continuous (verticalScale s) :=
  continuous_fst.prodMk (continuous_const.mul continuous_snd)

local instance : (volume : Measure Plane).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

theorem integral_verticalScale {s : ℝ} (hs : 0 < s) (f : Plane → ℝ) :
    (∫ p, f (verticalScale s p)) = s⁻¹ * ∫ p, f p := by
  let b := Module.Basis.finTwoProd ℝ
  let L := Matrix.toLin b b !![(1 : ℝ), 0; 0, s]
  have he : verticalScale s = (L : Plane → Plane) := by
    funext p
    simp [verticalScale, L, b]
  have hd : LinearMap.det L = s := by
    rw [show L = Matrix.toLin b b !![(1 : ℝ), 0; 0, s] from rfl,
      LinearMap.det_toLin, Matrix.det_fin_two]
    simp
  have hn := hd.trans_ne hs.ne'
  have hm : MeasurableEmbedding L :=
    (L.equivOfDetNeZero hn).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  rw [he, ← hm.integral_map, Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn,
    hd, abs_of_pos (inv_pos.mpr hs), integral_smul_measure, ENNReal.toReal_ofReal
      (inv_nonneg.mpr hs.le), smul_eq_mul]

theorem mem_ellipse_verticalScale (hR : 0 < R) (he : 0 < e) (p : Plane) :
    verticalScale (e / R) p ∈ ellipseSet c R e ↔ p ∈ ellipseSet c R R := by
  have h : (e / R * p.2) ^ 2 / e ^ 2 = p.2 ^ 2 / R ^ 2 := by field_simp
  simp only [ellipseSet, mem_setOf_eq, verticalScale, h]

/-- The disk is centered at `(c, 0)`. Its radius is `R`, independent of `e`. -/
theorem areaEval_ellipseDensity (c Ω : ℝ) (hR : 0 < R) (he : 0 < e) (f : Plane → ℝ) :
    areaEval (ellipseDensity c R e Ω) f =
      Ω * ∫ p in ellipseSet c R R, f (verticalScale (e / R) p) := by
  have h := integral_verticalScale (div_pos he hR)
    (fun p => ellipseDensity c R e Ω p * f p)
  have hfun : (fun p => ellipseDensity c R e Ω (verticalScale (e / R) p) *
      f (verticalScale (e / R) p)) = fun p =>
      (Ω * R / e) * (ellipseSet c R R).indicator (fun q => f (verticalScale (e / R) q)) p := by
    funext p
    by_cases hp : p ∈ ellipseSet c R R
    · rw [ellipseDensity_of_mem ((mem_ellipse_verticalScale hR he p).2 hp),
        indicator_of_mem hp]
    · rw [ellipseDensity_of_notMem (mt (mem_ellipse_verticalScale hR he p).1 hp),
        indicator_of_notMem hp, zero_mul, mul_zero]
  rw [hfun, integral_const_mul, integral_indicator (measurableSet_ellipseSet c R R)] at h
  unfold areaEval
  rw [← mul_right_inj' (inv_ne_zero (div_pos he hR).ne'), ← h]
  rw [inv_div]
  ring

theorem disk_vertical_slice (hR : 0 < R) (x y : ℝ) :
    (x, y) ∈ ellipseSet c R R ↔
      y ∈ Ioo (-Real.sqrt (R ^ 2 - (x - c) ^ 2)) (Real.sqrt (R ^ 2 - (x - c) ^ 2)) := by
  change (x - c) ^ 2 / R ^ 2 + y ^ 2 / R ^ 2 < 1 ↔ _ < y ∧ y < _
  rw [← abs_lt, Real.lt_sqrt (abs_nonneg _), sq_abs, ← add_div, div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

theorem disk_horizontal_marginal (c Ω : ℝ) (hR : 0 < R) {f : Plane → ℝ} (hf : Continuous f) :
    (Ω * ∫ p in ellipseSet c R R, f (p.1, 0)) =
      ∫ x : ℝ, 2 * Ω * Real.sqrt (R ^ 2 - (x - c) ^ 2) * f (x, 0) := by
  let g : Plane → ℝ := fun p => f (p.1, 0)
  have hg : Continuous g := hf.comp (continuous_fst.prodMk continuous_const)
  have hi : IntegrableOn g (ellipseSet c R R) :=
    (hg.continuousOn.integrableOn_compact
      (isBounded_ellipseSet c hR hR).isCompact_closure).mono_set subset_closure
  change Ω * (∫ p in ellipseSet c R R, g p) = _
  have hm := measurableSet_ellipseSet c R R
  rw [← integral_indicator hm, Measure.volume_eq_prod, integral_prod _
    (hi.integrable_indicator hm), ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  let d := Real.sqrt (R ^ 2 - (x - c) ^ 2)
  have hslice : (fun y : ℝ => (ellipseSet c R R).indicator g (x, y)) =
      (Ioo (-d) d).indicator (fun _ => f (x, 0)) := by
    funext y
    simp only [indicator, disk_vertical_slice hR, g, d]
  dsimp only
  rw [hslice, integral_indicator measurableSet_Ioo, setIntegral_const, Real.volume_real_Ioo,
    max_eq_left (by have h : 0 ≤ d := Real.sqrt_nonneg _; linarith), smul_eq_mul]
  unfold d
  ring

/-- A positive minor semiaxis strictly smaller than `R`, tending to zero. -/
def ellipseMinor (R : ℝ) (n : ℕ) : ℝ := R / ((n : ℝ) + 2)

theorem ellipseMinor_pos (hR : 0 < R) (n : ℕ) : 0 < ellipseMinor R n := by
  unfold ellipseMinor
  positivity

theorem ellipseMinor_lt (hR : 0 < R) (n : ℕ) : ellipseMinor R n < R :=
  div_lt_self hR (by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem tendsto_ellipseMinor (R : ℝ) : Tendsto (ellipseMinor R) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

/-- No common velocity bound enters this limit. After scaling, the tests
converge pointwise on a fixed disk and admit a common bound there. -/
theorem weakLimit_ellipseDensity_of_tendsto (c Ω : ℝ) (hR : 0 < R)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (ht : Tendsto ε atTop (𝓝 0)) :
    WeakLimit (fun n => ellipseDensity c R (ε n) Ω)
      (fun f => ∫ x : ℝ, 2 * Ω * Real.sqrt (R ^ 2 - (x - c) ^ 2) * f (x, 0)) := by
  intro f hf
  obtain ⟨K, hK, htail⟩ := mem_cocompact.mp (Metric.tendsto_nhds.mp hf.2 1 zero_lt_one)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf.1.continuousOn
  have hb : ∀ p, ‖f p‖ ≤ max B 1 := by
    intro p
    by_cases hp : p ∈ K
    · exact (hB p hp).trans (le_max_left _ _)
    · rw [← dist_zero_right]
      exact (le_of_lt (htail hp)).trans (le_max_right _ _)
  have hbint : IntegrableOn (fun _ : Plane => max B 1) (ellipseSet c R R) :=
    integrableOn_const (isBounded_ellipseSet c hR hR).measure_lt_top.ne
  have hlim : ∀ p : Plane, Tendsto (fun n => f (verticalScale (ε n / R) p)) atTop
      (𝓝 (f (p.1, 0))) := by
    intro p
    refine (hf.1.tendsto _).comp ?_
    have hv := tendsto_const_nhds (x := p.1) |>.prodMk_nhds ((ht.div_const R).mul_const p.2)
    simpa only [zero_div, zero_mul] using hv
  have hi := tendsto_integral_of_dominated_convergence
    (F := fun n p => f (verticalScale (ε n / R) p)) (f := fun p => f (p.1, 0))
    (fun _ => max B 1)
    (fun n => (hf.1.comp (continuous_verticalScale _)).aestronglyMeasurable)
    hbint (fun _ => ae_of_all _ fun _ => hb _) (ae_of_all _ hlim)
  simp only [areaEval_ellipseDensity c Ω hR (hε _)]
  rw [← disk_horizontal_marginal c Ω hR hf.1]
  exact hi.const_mul Ω

theorem weakLimit_ellipseDensity (c Ω : ℝ) (hR : 0 < R) :
    WeakLimit (fun n => ellipseDensity c R (ellipseMinor R n) Ω)
      (fun f => ∫ x : ℝ, 2 * Ω * Real.sqrt (R ^ 2 - (x - c) ^ 2) * f (x, 0)) :=
  weakLimit_ellipseDensity_of_tendsto c Ω hR (ellipseMinor_pos hR) (tendsto_ellipseMinor R)

end VortexSheets
