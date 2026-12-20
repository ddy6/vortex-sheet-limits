import VortexSheets.EllipseChord
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Interior velocity of the Kirchhoff ellipse

Pair slopes `t` and `-t` to cancel the odd terms. The remainder is a sum
of two dilations of `1 / (1 + t²)`. Their integrals determine the two
coefficients of the linear velocity field inside the patch.
-/

noncomputable section
namespace VortexSheets
open MeasureTheory Real

variable {c R e : ℝ} {p : Plane}

private def firstCoeff (R e x y : ℝ) : Plane :=
  (8 * κ / (R ^ 2 - e ^ 2)) • (-(R ^ 2 * y), -(e ^ 2 * x))

private def secondCoeff (R e x y : ℝ) : Plane :=
  (8 * κ / (R ^ 2 - e ^ 2)) • (R ^ 2 * y, R ^ 2 * x)

private theorem paired_chords (he : 0 < e) (heR : e < R) (x y t : ℝ) :
    chordVelocity R e x y t + chordVelocity R e x y (-t) =
      (1 + t ^ 2)⁻¹ • firstCoeff R e x y +
      (1 + ((R / e) * t) ^ 2)⁻¹ • secondCoeff R e x y := by
  have hsub : 0 < R ^ 2 - e ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ heR he.le (by decide))
  have hfactor : 1 + (R / e * t) ^ 2 = (e ^ 2 + R ^ 2 * t ^ 2) / e ^ 2 := by
    field_simp
  rw [hfactor]
  ext <;> simp only [chordVelocity, firstCoeff, secondCoeff, neg_sq, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp <;> ring

private theorem chord_coefficients (he : 0 < e) (heR : e < R) (x y : ℝ) :
    π • firstCoeff R e x y + ((e / R) * π) • secondCoeff R e x y =
      (2 : ℝ) • (-(R * y) / (R + e), e * x / (R + e)) := by
  have hR := he.trans heR
  have hsub : 0 < R ^ 2 - e ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ heR he.le (by decide))
  have hπ := Real.pi_pos
  ext <;> simp only [firstCoeff, secondCoeff, κ, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp <;> ring

private theorem integral_chordVelocity (he : 0 < e) (heR : e < R) (x y : ℝ)
    (hi : Integrable (chordVelocity R e x y)) :
    (∫ t, chordVelocity R e x y t) = (-(R * y) / (R + e), e * x / (R + e)) := by
  have hR := he.trans heR
  have hscale : 0 < R / e := div_pos hR he
  have h₁ := integrable_inv_one_add_sq.smul_const (firstCoeff R e x y)
  have h₂ := (integrable_inv_one_add_sq.comp_mul_left' hscale.ne').smul_const
    (secondCoeff R e x y)
  have hscaled : (∫ t : ℝ, (1 + (R / e * t) ^ 2)⁻¹) = (e / R) * π := by
    rw [Measure.integral_comp_mul_left (fun t : ℝ => (1 + t ^ 2)⁻¹) (R / e),
      integral_univ_inv_one_add_sq, abs_of_pos (inv_pos.mpr hscale), inv_div, smul_eq_mul]
  have hpair :
      (2 : ℝ) • (∫ t, chordVelocity R e x y t) =
        (2 : ℝ) • (-(R * y) / (R + e), e * x / (R + e)) := by
    calc
      _ = ∫ t, chordVelocity R e x y t + chordVelocity R e x y (-t) := by
        rw [integral_add hi hi.comp_neg, integral_neg_eq_self, two_smul]
      _ = π • firstCoeff R e x y + ((e / R) * π) • secondCoeff R e x y := by
        simp_rw [paired_chords he heR x y]
        rw [integral_add h₁ h₂, integral_smul_const, integral_smul_const,
          integral_univ_inv_one_add_sq, hscaled]
      _ = _ := chord_coefficients he heR x y
  exact (smul_right_injective Plane (by norm_num : (2 : ℝ) ≠ 0)) hpair

/-- The interior velocity is derived from the whole-plane Biot–Savart
integral for a horizontal ellipse centered at `(c, 0)`. -/
theorem biotSavartVelocity_ellipseDensity (Ω : ℝ) (he : 0 < e) (heR : e < R)
    (hp : p ∈ ellipseSet c R e) :
    biotSavartVelocity (ellipseDensity c R e Ω) p =
      (Ω * R / e) • (-(R * p.2) / (R + e), e * (p.1 - c) / (R + e)) := by
  have hR := he.trans heR
  obtain ⟨hi, heq⟩ := integral_by_slope (ellipseKernel c R e p) (measurable_ellipseKernel c R e p)
    (integrable_ellipseKernel c hR he p)
  simp_rw [integral_ellipse_chord hR he hp] at hi heq
  rw [biotSavartVelocity_ellipse_eq_integral, heq, integral_chordVelocity he heR _ _ hi]

end VortexSheets
