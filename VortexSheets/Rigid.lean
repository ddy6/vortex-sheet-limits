import VortexSheets.RigidBase
import VortexSheets.Rows

/-!
# Covariance of equilibrium and weak-* convergence

A change to oriented rigid coordinates pulls back the velocity and the
moving frame by the inverse rotation. The offset in the rotational field
contributes to the translation parameter. These identities use the
unsymmetrized stationary transport equation.
-/

noncomputable section
namespace VortexSheets.Rigid
open MeasureTheory Filter Topology
open scoped ContDiff

variable (T : Rigid)

theorem fderiv_comp_toPlane {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (p v : Plane) :
    fderiv ℝ (φ ∘ T.toPlane) p v = fderiv ℝ φ (T.toPlane p) (T.rotation v) := by
  have hT : HasFDerivAt T.toPlane T.rotation.toContinuousLinearMap p :=
    T.rotation.hasFDerivAt.const_add T.o
  rw [((Flatten.diff hφ (T.toPlane p)).hasFDerivAt.comp p hT).fderiv]
  rfl

/-- The transport integral is invariant when the test and vorticity are
pulled back and the velocity field is expressed in the new frame. -/
theorem transport_integral (w : Plane → ℝ) (V : Plane → Plane) {φ : Plane → ℝ}
    (hφ : ContDiff ℝ ∞ φ) :
    (∫ p, w (T.toPlane p) * fderiv ℝ (φ ∘ T.toPlane) p
      (biotSavartVelocity (fun q => w (T.toPlane q)) p - T.rotation.symm (V (T.toPlane p)))) =
    ∫ p, w p * fderiv ℝ φ p (biotSavartVelocity w p - V p) := by
  rw [← T.integral_toPlane (fun p => w p * fderiv ℝ φ p (biotSavartVelocity w p - V p))]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  dsimp only
  rw [T.fderiv_comp_toPlane hφ, T.velocity_pullback, ← map_sub, T.rotation.apply_symm_apply]

theorem stationary_iff {w : Plane → ℝ} {V : Plane → Plane} :
    Stationary (fun p => w (T.toPlane p)) (fun p => T.rotation.symm (V (T.toPlane p))) ↔
      Stationary w V := by
  constructor
  · intro h φ hφ hc
    rw [← T.transport_integral w V hφ]
    exact h (φ ∘ T.toPlane) (hφ.comp T.smooth_toPlane) (hc.comp_homeomorph T.homeomorph)
  · intro h φ hφ hc
    have hcomp : (φ ∘ T.fromPlane) ∘ T.toPlane = φ := by
      funext p
      simp
    have heq := T.transport_integral w V (hφ.comp T.smooth_fromPlane)
    rw [hcomp, h (φ ∘ T.fromPlane) (hφ.comp T.smooth_fromPlane)
      (hc.comp_homeomorph T.homeomorph.symm)] at heq
    exact heq

/-- Translation velocity in coordinates based at `T.o`. -/
def pullFrame (a b Ω : ℝ) : Plane := T.rotation.symm ((a, b) + Ω • turn T.o)

theorem pullFrame_field (a b Ω : ℝ) (p : Plane) :
    T.rotation.symm ((a, b) + Ω • turn (T.toPlane p)) = T.pullFrame a b Ω + Ω • turn p := by
  have h : turn (T.toPlane p) = turn T.o + T.rotation (turn p) := by
    rw [toPlane, ← T.turn_rotation]
    ext <;> simp [turn, add_comm]
  rw [h, smul_add, ← add_assoc, map_add, map_smul, T.rotation.symm_apply_apply]
  rfl

/-- Passing to or from any translated, positively oriented orthonormal frame
preserves the full relative-equilibrium condition and angular speed. -/
theorem equilibrium_iff {w : Plane → ℝ} {a b Ω : ℝ} :
    Equilibrium (fun p => w (T.toPlane p)) (T.pullFrame a b Ω).1 (T.pullFrame a b Ω).2 Ω ↔
      Equilibrium w a b Ω := by
  have hs := T.stationary_iff (w := w) (V := fun p => (a, b) + Ω • turn p)
  simp only [T.pullFrame_field] at hs
  constructor
  · intro h
    have he : (fun p => w (T.toPlane p)) ∘ T.fromPlane = w := by funext p; simp
    refine ⟨?_, ?_, ?_, hs.mp h.stationary⟩
    · exact he ▸ (h.measurable.comp T.continuous_fromPlane.measurable)
    · obtain ⟨M, hM⟩ := h.bounded
      exact ⟨M, fun p => by simpa using hM (T.fromPlane p)⟩
    · have hc : HasCompactSupport ((fun p => w (T.toPlane p)) ∘ T.fromPlane) :=
        h.compact.comp_homeomorph T.homeomorph.symm
      exact he ▸ hc
  · intro h
    obtain ⟨M, hM⟩ := h.bounded
    exact ⟨h.measurable.comp T.continuous_toPlane.measurable, ⟨M, fun p => hM (T.toPlane p)⟩,
      h.compact.comp_homeomorph T.homeomorph, hs.mpr h.stationary⟩

theorem isC0_comp_toPlane {f : Plane → ℝ} (hf : IsC0 f) : IsC0 (f ∘ T.toPlane) :=
  ⟨hf.1.comp T.continuous_toPlane, hf.2.comp (show Tendsto T.toPlane (cocompact Plane)
    (cocompact Plane) from T.homeomorph.map_cocompact.le)⟩

theorem isC0_comp_fromPlane {f : Plane → ℝ} (hf : IsC0 f) : IsC0 (f ∘ T.fromPlane) :=
  ⟨hf.1.comp T.continuous_fromPlane, hf.2.comp (show Tendsto T.fromPlane (cocompact Plane)
    (cocompact Plane) from T.homeomorph.symm.map_cocompact.le)⟩

theorem areaEval_pullback (w f : Plane → ℝ) :
    areaEval (fun p => w (T.toPlane p)) f = areaEval w (f ∘ T.fromPlane) := by
  unfold areaEval
  rw [← T.integral_toPlane (fun p => w p * (f ∘ T.fromPlane) p)]
  simp

/-- Weak-* convergence in the new coordinates evaluates a test on the original
limit after composition with the inverse coordinate map. -/
theorem weakLimit_iff {w : ℕ → Plane → ℝ} {L : (Plane → ℝ) → ℝ} :
    WeakLimit (fun n p => w n (T.toPlane p)) (fun f => L (f ∘ T.fromPlane)) ↔
    WeakLimit w L := by
  constructor
  · intro h f hf
    have ht := h (f ∘ T.toPlane) (T.isC0_comp_toPlane hf)
    have he : (f ∘ T.toPlane) ∘ T.fromPlane = f := by funext p; simp
    simpa only [T.areaEval_pullback, he] using ht
  · intro h f hf
    simp only [T.areaEval_pullback]
    exact h (f ∘ T.fromPlane) (T.isC0_comp_fromPlane hf)

end VortexSheets.Rigid
