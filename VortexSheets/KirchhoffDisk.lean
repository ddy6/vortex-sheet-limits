import VortexSheets.RigidBase
import VortexSheets.Marginal
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The tangent field of an ellipse

Rotations about the center preserve a round disk and area. Differentiating
the integral of a smooth test along these rotations gives zero. Vertical
scaling transfers this calculation to each nondegenerate ellipse.
-/

noncomputable section
namespace VortexSheets
open Filter Topology MeasureTheory Set
open scoped ContDiff

namespace Disk

/-- Rotate through angle `t` about the point `(c, 0)`. -/
def spin (c t : ℝ) : Rigid :=
  ⟨(c - Real.cos t * c, -Real.sin t * c), Real.cos t, Real.sin t, Real.cos_sq_add_sin_sq t⟩

theorem spin_center (c t : ℝ) : (spin c t).toPlane (c, 0) = (c, 0) := by
  ext <;> simp [Rigid.toPlane, Rigid.rotation_apply, spin]

theorem spin_zero (c : ℝ) (p : Plane) : (spin c 0).toPlane p = p := by
  ext <;> simp [Rigid.toPlane, Rigid.rotation_apply, spin]

theorem spin_sub (c t : ℝ) (p : Plane) :
    (spin c t).toPlane p - (c, 0) = (spin c t).rotation (p - (c, 0)) := by
  simpa only [spin_center] using (spin c t).toPlane_sub_toPlane p (c, 0)

theorem spin_mem (c R t : ℝ) (p : Plane) :
    (spin c t).toPlane p ∈ ellipseSet c R R ↔ p ∈ ellipseSet c R R := by
  have h : ∀ q : Plane, q ∈ ellipseSet c R R ↔ radSq (q - (c, 0)) / R ^ 2 < 1 := by
    intro q
    simp [ellipseSet, radSq, add_div]
  rw [h, h, spin_sub, Rigid.radSq_rotation]

theorem integral_spin (c R t : ℝ) (φ : Plane → ℝ) :
    (∫ p in ellipseSet c R R, φ ((spin c t).toPlane p)) = ∫ p in ellipseSet c R R, φ p := by
  have he : (spin c t).toPlane ⁻¹' ellipseSet c R R = ellipseSet c R R :=
    Set.ext fun p => spin_mem c R t p
  have h := (spin c t).integral_toPlane ((ellipseSet c R R).indicator φ)
  simp_rw [← indicator_comp_right (spin c t).toPlane, he, integral_indicator
    (measurableSet_ellipseSet c R R)] at h
  exact h

theorem deriv_spin (c t : ℝ) (p : Plane) :
    HasDerivAt (fun s => (spin c s).toPlane p) (turn ((spin c t).toPlane p - (c, 0))) t := by
  have h := (((Real.hasDerivAt_cos t).smul_const (p - (c, 0))).fun_add
    ((Real.hasDerivAt_sin t).smul_const (turn (p - (c, 0))))).const_add (c, (0 : ℝ))
  convert h using 1
  · funext s
    ext <;> simp [Rigid.toPlane, Rigid.rotation_apply, spin, turn] <;> ring
  · rw [spin_sub]
    ext <;> simp [Rigid.rotation_apply, spin, turn] <;> ring

/-- The derivative along the angular field integrates to zero on the disk.
The whole orbit stays in the disk, so one compact bound controls every angle. -/
theorem integral_turn (c : ℝ) {R : ℝ} (hR : 0 < R) {φ : Plane → ℝ}
    (hφ : ContDiff ℝ ∞ φ) :
    (∫ p in ellipseSet c R R, fderiv ℝ φ p (turn (p - (c, 0)))) = 0 := by
  let F := fun t p => φ ((spin c t).toPlane p)
  let G := fun p => fderiv ℝ φ p (turn (p - (c, 0)))
  let D := fun t p => G ((spin c t).toPlane p)
  have hF (t : ℝ) : Continuous (F t) := hφ.continuous.comp (spin c t).continuous_toPlane
  have hG : Continuous G := (Flatten.smooth_D hφ).continuous.clm_apply
    (continuous_turn.comp (continuous_id.sub continuous_const))
  have hD (t : ℝ) : Continuous (D t) := hG.comp (spin c t).continuous_toPlane
  have hdiff (p : Plane) (t : ℝ) : HasDerivAt (fun s => F s p) (D t p) t :=
    (Flatten.diff hφ _).hasFDerivAt.comp_hasDerivAt t (deriv_spin c t p)
  have hK := (isBounded_ellipseSet c hR hR).isCompact_closure
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
  have hdom : ∀ᵐ p ∂volume.restrict (ellipseSet c R R), ∀ t ∈ Metric.ball (0 : ℝ) 1,
      ‖D t p‖ ≤ B := by
    filter_upwards [ae_restrict_mem (measurableSet_ellipseSet c R R)] with p hp t _
    exact hB _ (subset_closure ((spin_mem c R t p).2 hp))
  have hint : IntegrableOn (F 0) (ellipseSet c R R) :=
    ((hF 0).continuousOn.integrableOn_compact hK).mono_set subset_closure
  have hconst : IntegrableOn (fun _ : Plane => B) (ellipseSet c R R) :=
    integrableOn_const (isBounded_ellipseSet c hR hR).measure_lt_top.ne
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (x₀ := 0) zero_lt_one
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable) hint
    (hD 0).aestronglyMeasurable hdom hconst
    (ae_of_all _ fun p t _ => hdiff p t)).2
  have he : (fun t => ∫ p in ellipseSet c R R, F t p) =
      (fun _ : ℝ => ∫ p in ellipseSet c R R, φ p) :=
    funext fun t => integral_spin c R t φ
  rw [he] at hd
  simpa only [D, G, spin_zero] using hd.unique (hasDerivAt_const (0 : ℝ) _)

end Disk

theorem smooth_verticalScale (s : ℝ) : ContDiff ℝ ∞ (verticalScale s) :=
  contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)

theorem fderiv_verticalScale {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (s : ℝ) (p v : Plane) :
    fderiv ℝ (φ ∘ verticalScale s) p v = fderiv ℝ φ (verticalScale s p) (verticalScale s v) := by
  have hS : HasFDerivAt (verticalScale s) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (s • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul s)
  rw [((Flatten.diff hφ _).hasFDerivAt.comp p hS).fderiv]
  rfl

/-- The stretched angular field is tangent to the stretched disk. -/
theorem integral_scaled_turn (c s : ℝ) {R : ℝ} (hR : 0 < R) {φ : Plane → ℝ}
    (hφ : ContDiff ℝ ∞ φ) :
    (∫ p in ellipseSet c R R,
      fderiv ℝ φ (verticalScale s p) (verticalScale s (turn (p - (c, 0))))) = 0 := by
  simp_rw [← fderiv_verticalScale hφ]
  exact Disk.integral_turn c hR (hφ.comp (smooth_verticalScale s))

end VortexSheets
