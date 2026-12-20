import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# Uniform total variation from weak-* convergence

The functional on real continuous tests vanishing at infinity defined by an
integrable planar density has norm equal to its absolute integral. To recover
the norm from below we approximate its sign in the finite measure with density
`|ω|`, keeping the tests in the unit ball. Banach–Steinhaus then applies
without any common bound on the supports.
-/

noncomputable section
namespace VortexSheets
open Filter MeasureTheory Topology ZeroAtInfty

variable {ω : (ℝ × ℝ) → ℝ}

private theorem norm_mul_test_le (ω : (ℝ × ℝ) → ℝ) (f : C₀(ℝ × ℝ, ℝ)) (p : ℝ × ℝ) :
    ‖ω p * f p‖ ≤ |ω p| * ‖f‖ := by
  rw [norm_mul, Real.norm_eq_abs (ω p)]
  exact mul_le_mul_of_nonneg_left (f.toBCF.norm_coe_le_norm p) (abs_nonneg _)

theorem integrable_mul_zeroAtInfty (hω : Integrable ω) (f : C₀(ℝ × ℝ, ℝ)) :
    Integrable (fun p => ω p * f p) :=
  (hω.abs.mul_const ‖f‖).mono' (hω.1.mul (map_continuous f).aestronglyMeasurable)
    (ae_of_all _ (norm_mul_test_le ω f))

private theorem norm_integral_mul_test_le (hω : Integrable ω) (f : C₀(ℝ × ℝ, ℝ)) :
    ‖∫ p, ω p * f p‖ ≤ (∫ p, |ω p|) * ‖f‖ := by
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le (hω.abs.mul_const ‖f‖)
    (ae_of_all _ (norm_mul_test_le ω f))

/-- A signed planar density acts continuously on tests vanishing at infinity. -/
def densityFunctional (hω : Integrable ω) : C₀(ℝ × ℝ, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ p, ω p * f p
      map_add' := by
        intro f g
        simp only [ZeroAtInftyContinuousMap.add_apply, mul_add]
        exact integral_add (integrable_mul_zeroAtInfty hω f) (integrable_mul_zeroAtInfty hω g)
      map_smul' := by
        intro c f
        simp only [ZeroAtInftyContinuousMap.smul_apply, RingHom.id_apply, smul_eq_mul,
          mul_left_comm (ω _) c, integral_const_mul] }
    (∫ p, |ω p|) (norm_integral_mul_test_le hω)

@[simp] theorem densityFunctional_apply (hω : Integrable ω) (f : C₀(ℝ × ℝ, ℝ)) :
    densityFunctional hω f = ∫ p, ω p * f p := rfl

/-- Clipping a compactly supported approximant to `[-1, 1]`
does not increase the error at any point where the target lies in that interval. -/
private theorem approx_unit_ball (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν]
    {s : (ℝ × ℝ) → ℝ} (hs : Measurable s) (hs₁ : ∀ p, |s p| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : C₀(ℝ × ℝ, ℝ), ‖f‖ ≤ 1 ∧ (∫ p, ‖s p - f p‖ ∂ν) ≤ ε := by
  have hsi : Integrable s ν :=
    (integrable_const (1 : ℝ)).mono' hs.aestronglyMeasurable (ae_of_all _ hs₁)
  obtain ⟨g, hg, herror, hgc, hgi⟩ := hsi.exists_hasCompactSupport_integral_sub_le hε
  let f : C₀(ℝ × ℝ, ℝ) :=
    { toFun := fun p => max (min (g p) 1) (-1)
      continuous_toFun := (hgc.min continuous_const).max continuous_const
      zero_at_infty' := by
        simpa using (hg.is_zero_at_infty.min (tendsto_const_nhds (x := (1 : ℝ)))).max
          (tendsto_const_nhds (x := (-1 : ℝ))) }
  refine ⟨f, ?_, ?_⟩
  · change ‖f.toBCF‖ ≤ 1
    refine (BoundedContinuousFunction.norm_le zero_le_one).2 fun p => ?_
    exact abs_le.mpr ⟨le_max_right _ _, max_le (min_le_right _ _) (neg_le_self zero_le_one)⟩
  · refine le_trans ?_ herror
    refine integral_mono_of_nonneg (ae_of_all _ (fun _ => norm_nonneg _))
      (hsi.sub hgi).norm (ae_of_all _ fun p => ?_)
    change |s p - max (min (g p) 1) (-1)| ≤ |s p - g p|
    obtain ⟨hl, hu⟩ := abs_le.mp (hs₁ p)
    have h := (abs_max_sub_max_le_abs (min (s p) 1) (min (g p) 1) (-1)).trans
      (abs_min_sub_min_le_max (s p) 1 (g p) 1)
    simpa only [min_eq_left hu, max_eq_left hl, sub_self, abs_zero,
      max_eq_left (abs_nonneg (s p - g p))] using h

private theorem approx_variation (hω : Integrable ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : C₀(ℝ × ℝ, ℝ), ‖f‖ ≤ 1 ∧ (∫ p, |ω p|) - densityFunctional hω f ≤ ε := by
  let ν := volume.withDensity (fun p => ENNReal.ofReal |ω p|)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hω.abs.2
  let s : (ℝ × ℝ) → ℝ := fun p => if hω.aemeasurable.mk ω p < 0 then -1 else 1
  have hs : Measurable s := Measurable.ite
    (measurableSet_lt hω.aemeasurable.measurable_mk measurable_const)
    measurable_const measurable_const
  have hs₁ (p) : |s p| ≤ 1 := by unfold s; split <;> simp
  obtain ⟨f, hf, herror⟩ := approx_unit_ball ν hs hs₁ hε
  refine ⟨f, hf, ?_⟩
  rw [densityFunctional_apply, ← integral_sub hω.abs (integrable_mul_zeroAtInfty hω f)]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine le_trans (le_of_eq ?_) herror
  unfold ν
  rw [integral_withDensity_eq_integral_toReal_smul₀ hω.abs.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hω.aemeasurable.ae_eq_mk] with p hp
  have hsign : |ω p| = ω p * s p := by
    unfold s
    rw [← hp]
    split
    · rename_i h; rw [abs_of_neg h, mul_neg_one]
    · rename_i h; rw [abs_of_nonneg (le_of_not_gt h), mul_one]
  rw [ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, hsign, ← mul_sub, norm_mul,
    Real.norm_eq_abs (ω p), ← hsign]

/-- The operator norm on continuous tests vanishing at infinity is total variation. -/
theorem norm_densityFunctional (hω : Integrable ω) :
    ‖densityFunctional hω‖ = ∫ p, |ω p| := by
  apply le_antisymm
  · exact (densityFunctional hω).opNorm_le_bound (integral_nonneg fun _ => abs_nonneg _)
      (norm_integral_mul_test_le hω)
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨f, hf, herror⟩ := approx_variation hω hε
    have hbound : densityFunctional hω f ≤ ‖densityFunctional hω‖ :=
      (le_abs_self _).trans (((densityFunctional hω).le_opNorm f).trans
        (mul_le_of_le_one_right (norm_nonneg _) hf))
    rw [add_comm]
    exact (sub_le_iff_le_add.mp herror).trans (add_le_add_left hbound _)

/-- Pointwise boundedness on continuous tests vanishing at infinity suffices
for uniform control of the absolute integrals. -/
theorem uniform_variation_of_bounded (ω : ℕ → (ℝ × ℝ) → ℝ) (hω : ∀ n, Integrable (ω n))
    (hb : ∀ f : (ℝ × ℝ) → ℝ, Continuous f → Tendsto f (cocompact (ℝ × ℝ)) (𝓝 0) →
      ∃ C : ℝ, ∀ n, |∫ p, ω n p * f p| ≤ C) :
    ∃ M : ℝ, ∀ n, (∫ p, |ω n p|) ≤ M := by
  obtain ⟨M, hM⟩ := banach_steinhaus (g := fun n => densityFunctional (hω n))
    (fun f => hb f (map_continuous f) (zero_at_infty f))
  exact ⟨M, fun n => (norm_densityFunctional (hω n)).ge.trans (hM n)⟩

/-- Weak-* convergence gives uniform total variation, independently of the
limit values and without a common support assumption. -/
theorem uniform_variation_of_tendsto (ω : ℕ → (ℝ × ℝ) → ℝ) (hω : ∀ n, Integrable (ω n))
    (h : ∀ f : (ℝ × ℝ) → ℝ, Continuous f → Tendsto f (cocompact (ℝ × ℝ)) (𝓝 0) →
      ∃ l : ℝ, Tendsto (fun n => ∫ p, ω n p * f p) atTop (𝓝 l)) :
    ∃ M : ℝ, ∀ n, (∫ p, |ω n p|) ≤ M := by
  apply uniform_variation_of_bounded ω hω
  intro f hf hf₀
  obtain ⟨l, hl⟩ := h f hf hf₀
  obtain ⟨C, hC⟩ := hl.abs.bddAbove_range
  exact ⟨C, fun n => hC ⟨n, rfl⟩⟩

end VortexSheets
