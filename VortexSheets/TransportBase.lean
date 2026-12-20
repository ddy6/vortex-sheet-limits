import VortexSheets.Kernel
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Unforced whole-plane transport in a rigid frame

The Biot–Savart velocity is the integral of the ordinary vector kernel.
The equilibrium equation is the unsymmetrized weak transport law.
-/

noncomputable section
namespace VortexSheets
open MeasureTheory Set
open scoped ContDiff

/-- The whole-plane Biot–Savart kernel, set to zero at the origin. -/
def biotSavartKernel (z : Plane) : Plane :=
  (2 * κ / radSq z) • turn z

theorem biotSavartKernel_eq (z : Plane) :
    biotSavartKernel z = (1 / (2 * Real.pi * radSq z)) • turn z := by
  unfold biotSavartKernel κ
  congr 1
  rw [div_mul_eq_div_div]
  ring

@[simp] theorem biotSavartKernel_zero : biotSavartKernel 0 = 0 := by
  simp [biotSavartKernel, radSq]

@[simp] theorem biotSavartKernel_neg (z : Plane) :
    biotSavartKernel (-z) = -biotSavartKernel z := by simp [biotSavartKernel]

theorem measurable_biotSavartKernel : Measurable biotSavartKernel :=
  (measurable_const.div continuous_radSq.measurable).smul continuous_turn.measurable

theorem norm_biotSavartKernel_le (z : Plane) :
    ‖biotSavartKernel z‖ ≤ (2 * κ) * ‖z‖⁻¹ := by
  by_cases hz : z = 0
  · simp [hz]
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hκ : 0 ≤ 2 * κ := mul_nonneg (by norm_num) κ_nonneg
  rw [biotSavartKernel, norm_smul, norm_turn, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hκ (radSq_nonneg _))]
  calc
    _ ≤ (2 * κ / ‖z‖ ^ 2) * ‖z‖ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hκ (pow_pos hnorm _) (sq_norm_le_radSq z)) hnorm.le
    _ = _ := by rw [sq, div_mul_eq_div_div, div_mul_cancel₀ _ hnorm.ne', div_eq_mul_inv]

/-- No background field is added to the induced velocity. -/
def biotSavartVelocity (w : Plane → ℝ) (p : Plane) : Plane :=
  ∫ q, w q • biotSavartKernel (p - q)

/-- The stationary transport equation against every smooth compactly supported test. -/
def Stationary (w : Plane → ℝ) (V : Plane → Plane) : Prop :=
  ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ p, w p * (fderiv ℝ φ p (biotSavartVelocity w p - V p))) = 0

/-- Bounded compactly supported vorticity in a frame with translation
`(a,b)` and angular velocity `Ω`. -/
structure Equilibrium (w : Plane → ℝ) (a b Ω : ℝ) : Prop where
  measurable : Measurable w
  bounded : ∃ M : ℝ, ∀ p, |w p| ≤ M
  compact : HasCompactSupport w
  stationary : Stationary w (fun p => (a, b) + Ω • turn p)

variable {w : Plane → ℝ} {a b Ω : ℝ}

theorem Equilibrium.integrable (h : Equilibrium w a b Ω) : Integrable w := by
  obtain ⟨M, hM⟩ := h.bounded
  rw [← integrableOn_iff_integrable_of_support_subset (subset_tsupport w)]
  exact (integrableOn_const (C := M) h.compact.isCompact.measure_lt_top.ne).mono'
    h.measurable.aestronglyMeasurable (ae_of_all _ hM)

/-- The weighted integral of every continuous scalar field exists on a patch. -/
theorem Equilibrium.integrable_mul (h : Equilibrium w a b Ω)
    {f : Plane → ℝ} (hf : Continuous f) : Integrable (fun p => w p * f p) := by
  have hw : IntegrableOn w (tsupport w) := h.integrable.integrableOn
  refine (hw.mul_continuousOn hf.continuousOn h.compact.isCompact).integrable_of_forall_notMem_eq_zero
    fun p hp => ?_
  rw [image_eq_zero_of_notMem_tsupport hp, zero_mul]

/-- Stationarity in a translating frame is the zero-angular-velocity case. -/
theorem Equilibrium.of_translation (hm : Measurable w) (hb : ∃ M : ℝ, ∀ p, |w p| ≤ M)
    (hc : HasCompactSupport w) (hs : Stationary w (fun _ => (a, b))) :
    Equilibrium w a b 0 :=
  ⟨hm, hb, hc, by simpa using hs⟩

/-- Rotation about `c` has a translation term `-Ω Jc` in coordinates about zero. -/
theorem Equilibrium.of_rotation (c : Plane) (hm : Measurable w)
    (hb : ∃ M : ℝ, ∀ p, |w p| ≤ M) (hc : HasCompactSupport w)
    (hs : Stationary w (fun p => Ω • turn (p - c))) :
    Equilibrium w (Ω * c.2) (-(Ω * c.1)) Ω := by
  refine ⟨hm, hb, hc, ?_⟩
  have heq : (fun p => (Ω * c.2, -(Ω * c.1)) + Ω • turn p) =
      (fun p => Ω • turn (p - c)) := by
    funext p
    ext <;> simp [turn] <;> ring
  rw [heq]
  exact hs

/-- Constant-strength patches on arbitrary bounded measurable sets. -/
theorem Equilibrium.of_patch {s : Set Plane} (hs : MeasurableSet s)
    (hb : Bornology.IsBounded s) (γ : ℝ)
    (he : Stationary (s.indicator fun _ => γ) (fun p => (a, b) + Ω • turn p)) :
    Equilibrium (s.indicator fun _ => γ) a b Ω := by
  refine ⟨measurable_const.indicator hs, ⟨|γ|, ?_⟩, ?_, he⟩
  · intro p
    by_cases hp : p ∈ s <;> simp [hp]
  · refine HasCompactSupport.intro hb.isCompact_closure fun p hp => ?_
    exact indicator_of_notMem (fun h => hp (subset_closure h)) _

end VortexSheets
