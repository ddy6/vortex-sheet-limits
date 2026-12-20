import VortexSheets.TransportIntegrable

/-!
# Symmetrizing the stationary transport equation

Oddness exchanges the two evaluation points of the test derivative. Absolute
integrability justifies the exchange before taking the average. The frame
terms use the same three coefficients for every test.
-/

noncomputable section
namespace VortexSheets
open MeasureTheory
open scoped ContDiff

variable {w φ : Plane → ℝ} {a b Ω : ℝ}

/-- Oddness turns the sum of the two ordered contributions into twice
the weighted interaction, including on the diagonal. -/
theorem transportIntegrand_pair (w φ : Plane → ℝ) (p q : Plane) :
    w p * (w q * interaction φ p q) =
      (1 / 2 : ℝ) * (transportIntegrand w φ p q + transportIntegrand w φ q p) := by
  unfold transportIntegrand
  rw [← neg_sub p q, biotSavartKernel_neg]
  simp only [interaction, biotSavartKernel, map_smul, map_neg, smul_eq_mul,
    ContinuousLinearMap.sub_apply]
  ring

theorem Equilibrium.integral_transport (h : Equilibrium w a b Ω) (φ : Plane → ℝ) (p : Plane) :
    (∫ q, transportIntegrand w φ p q) = w p * fderiv ℝ φ p (biotSavartVelocity w p) := by
  unfold transportIntegrand biotSavartVelocity
  rw [integral_const_mul, (fderiv ℝ φ p).integral_comp_comm (h.integrable_velocity p)]

/-- The averaged double integral equals the original transport contribution. -/
theorem Equilibrium.interaction_eq_transport (h : Equilibrium w a b Ω)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ p, w p * (∫ q, w q * interaction φ p q)) =
      ∫ p, w p * fderiv ℝ φ p (biotSavartVelocity w p) := by
  have hi := h.integrable_transport hφ hc
  have hsum :
      (∫ p, ∫ q, transportIntegrand w φ p q + transportIntegrand w φ q p) =
        (∫ p, ∫ q, transportIntegrand w φ p q) + ∫ p, ∫ q, transportIntegrand w φ q p :=
    integral_integral_add hi hi.swap
  calc
    _ = ∫ p, ∫ q, w p * (w q * interaction φ p q) := by
      simp_rw [integral_const_mul]
    _ = (1 / 2 : ℝ) * (∫ p, ∫ q, transportIntegrand w φ p q + transportIntegrand w φ q p) := by
      simp_rw [transportIntegrand_pair, integral_const_mul]
    _ = ∫ p, ∫ q, transportIntegrand w φ p q := by
      rw [hsum, ← integral_integral_swap hi]
      ring
    _ = _ := by simp_rw [h.integral_transport]

private theorem frame_apply (L : Plane →L[ℝ] ℝ) (a b Ω : ℝ) (p : Plane) :
    L ((a, b) + Ω • turn p) =
      a * L (1, 0) + b * L (0, 1) + Ω * L (turn p) := by
  have he : (a, b) = a • ((1, 0) : Plane) + b • ((0, 1) : Plane) := by
    ext <;> simp
  rw [he, map_add, map_add, map_smul, map_smul, map_smul]
  rfl

/-- Integrate the three components of a rigid velocity field separately. -/
theorem Equilibrium.frame_integral (h : Equilibrium w a b Ω) (hφ : ContDiff ℝ ∞ φ) :
    (∫ p, w p * fderiv ℝ φ p ((a, b) + Ω • turn p)) =
      a * (∫ p, w p * fderiv ℝ φ p (1, 0)) +
      b * (∫ p, w p * fderiv ℝ φ p (0, 1)) +
      Ω * (∫ p, w p * fderiv ℝ φ p (turn p)) := by
  have hd := hφ.continuous_fderiv (by simp)
  have hx := (h.integrable_mul (hd.clm_apply (continuous_const (y := (1, 0))))).const_mul a
  have hy := (h.integrable_mul (hd.clm_apply (continuous_const (y := (0, 1))))).const_mul b
  have hr := (h.integrable_mul (hd.clm_apply continuous_turn)).const_mul Ω
  simp_rw [frame_apply, mul_add, mul_left_comm (w _) a, mul_left_comm (w _) b,
    mul_left_comm (w _) Ω]
  rw [integral_add (hx.add'' hy) hr, integral_add hx hy]
  simp only [integral_const_mul]

/-- Every smooth compactly supported test satisfies the symmetrized identity
for the same instantaneous rigid motion. -/
theorem Equilibrium.symm (h : Equilibrium w a b Ω)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ p, w p * (∫ q, w q * interaction φ p q)) =
      a * (∫ p, w p * fderiv ℝ φ p (1, 0)) +
      b * (∫ p, w p * fderiv ℝ φ p (0, 1)) +
      Ω * (∫ p, w p * fderiv ℝ φ p (turn p)) := by
  rw [h.interaction_eq_transport hφ hc, ← h.frame_integral hφ]
  have ht : Integrable (fun p => w p * fderiv ℝ φ p (biotSavartVelocity w p)) := by
    refine (h.integrable_transport hφ hc).integral_prod_left.congr (ae_of_all _ fun p => ?_)
    exact h.integral_transport φ p
  have hf := h.integrable_mul ((hφ.continuous_fderiv (by simp)).clm_apply
    ((continuous_const (y := (a, b))).add (continuous_const.smul continuous_turn :
      Continuous (fun p => Ω • turn p))))
  have hs := h.stationary φ hφ hc
  simp only [map_sub, mul_sub] at hs
  exact sub_eq_zero.mp ((integral_sub ht hf).symm.trans hs)

end VortexSheets
