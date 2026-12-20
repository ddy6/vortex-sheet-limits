import VortexSheets.EllipseVelocity
import VortexSheets.KirchhoffDisk

/-!
# Kirchhoff ellipses and the semicircle limit

In the frame rotating at the Kirchhoff speed, the induced velocity on the
ellipse is exactly the image of the angular field on a round disk. Its
transport integral vanishes. Letting the minor semiaxis shrink realizes the
semicircle density as a weak-* limit of these equilibria.
-/

noncomputable section
namespace VortexSheets
open Filter Topology MeasureTheory
open scoped ContDiff

variable {c R e : ℝ}

/-- Angular speed of the ellipse of strength `Ω R / e`. -/
def ellipseSpeed (R e Ω : ℝ) := Ω * R ^ 2 / (R + e) ^ 2

/-- At each point obtained by compressing the disk, the velocity relative
to the rotating frame is the correspondingly compressed tangent vector. -/
theorem ellipse_relative_velocity (Ω : ℝ) (he : 0 < e) (heR : e < R)
    {p : Plane} (hp : p ∈ ellipseSet c R R) :
    biotSavartVelocity (ellipseDensity c R e Ω) (verticalScale (e / R) p) -
      ellipseSpeed R e Ω • turn (verticalScale (e / R) p - (c, 0)) =
    ellipseSpeed R e Ω • verticalScale (e / R) (turn (p - (c, 0))) := by
  have hR := he.trans heR
  rw [biotSavartVelocity_ellipseDensity Ω he heR ((mem_ellipse_verticalScale hR he p).2 hp)]
  ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    turn, verticalScale, ellipseSpeed, sub_zero] <;> field_simp <;> ring

theorem stationary_ellipseDensity (c Ω : ℝ) (he : 0 < e) (heR : e < R) :
    Stationary (ellipseDensity c R e Ω) (fun p => ellipseSpeed R e Ω • turn (p - (c, 0))) := by
  intro φ hφ _
  have hR := he.trans heR
  let f := fun p : Plane => fderiv ℝ φ p
    (biotSavartVelocity (ellipseDensity c R e Ω) p - ellipseSpeed R e Ω • turn (p - (c, 0)))
  change areaEval (ellipseDensity c R e Ω) f = 0
  rw [areaEval_ellipseDensity c Ω hR he]
  have heq :
      (∫ p in ellipseSet c R R, f (verticalScale (e / R) p)) =
      ∫ p in ellipseSet c R R, ellipseSpeed R e Ω *
        fderiv ℝ φ (verticalScale (e / R) p) (verticalScale (e / R) (turn (p - (c, 0)))) := by
    refine setIntegral_congr_fun (measurableSet_ellipseSet c R R) fun p hp => ?_
    dsimp only [f]
    rw [ellipse_relative_velocity Ω he heR hp, map_smul, smul_eq_mul]
  rw [heq, integral_const_mul, integral_scaled_turn c _ hR hφ, mul_zero, mul_zero]

/-- A constant-strength Kirchhoff patch rotating about `(c, 0)` satisfies
the unsymmetrized equilibrium equation with its own Biot–Savart velocity. -/
theorem equilibrium_ellipseDensity (c Ω : ℝ) (he : 0 < e) (heR : e < R) :
    Equilibrium (ellipseDensity c R e Ω) 0 (-(ellipseSpeed R e Ω * c)) (ellipseSpeed R e Ω) := by
  have hR := he.trans heR
  simpa only [mul_zero] using Equilibrium.of_rotation (c, 0)
    (measurable_ellipseDensity c R e Ω) ⟨_, abs_ellipseDensity_le c R e Ω⟩
    (hasCompactSupport_ellipseDensity c Ω hR he) (stationary_ellipseDensity c Ω he heR)

/-- The angular speeds tend to the parameter specifying the limit density. -/
theorem tendsto_ellipseSpeed (Ω : ℝ) (hR : 0 < R) :
    Tendsto (fun n => ellipseSpeed R (ellipseMinor R n) Ω) atTop (𝓝 Ω) := by
  have h := (tendsto_const_nhds (x := Ω * R ^ 2)).div
    (((tendsto_ellipseMinor R).const_add R).pow 2) (by positivity)
  simpa [ellipseSpeed, hR.ne'] using h

end VortexSheets
