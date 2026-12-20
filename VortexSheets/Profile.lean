import VortexSheets.Marginal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Semicircle profiles and circulation

The profile vanishes outside a bounded interval because the real square root
is zero on nonpositive inputs. For nonzero strength its topological support is
the whole closed interval. The area patches and their limit have exactly the
same signed and absolute masses.
-/

noncomputable section
namespace VortexSheets
open MeasureTheory Set

/-- The limiting density of a family of collapsing Kirchhoff ellipses. -/
def profile (c R Ω x : ℝ) : ℝ := 2 * Ω * Real.sqrt (R ^ 2 - (x - c) ^ 2)

variable {c R Ω e : ℝ}

theorem continuous_profile (c R Ω : ℝ) : Continuous (profile c R Ω) :=
  continuous_const.mul (continuous_const.sub ((continuous_id.sub continuous_const).pow 2)).sqrt

theorem profile_nonneg (c R : ℝ) (hΩ : 0 ≤ Ω) (x : ℝ) : 0 ≤ profile c R Ω x :=
  mul_nonneg (mul_nonneg (by norm_num) hΩ) (Real.sqrt_nonneg _)

theorem profile_nonpos (c R : ℝ) (hΩ : Ω ≤ 0) (x : ℝ) : profile c R Ω x ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hΩ)
    (Real.sqrt_nonneg _)

theorem abs_profile (c R Ω x : ℝ) : |profile c R Ω x| = profile c R |Ω| x := by
  rw [profile, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos
    (show (0 : ℝ) < 2 by norm_num)]
  rfl

private theorem chord_pos (c R x : ℝ) :
    0 < Real.sqrt (R ^ 2 - (x - c) ^ 2) ↔ x ∈ Ioo (c - |R|) (c + |R|) := by
  rw [Real.sqrt_pos, sub_pos, sq_lt_sq, abs_lt, mem_Ioo]
  constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith

theorem profile_eq_zero_of_notMem {x : ℝ} (h : x ∉ Ioo (c - |R|) (c + |R|)) :
    profile c R Ω x = 0 := by
  have h0 := le_of_not_gt (mt (chord_pos c R x).mp h)
  rw [profile, h0.antisymm (Real.sqrt_nonneg _), mul_zero]

theorem hasCompactSupport_profile (c R Ω : ℝ) : HasCompactSupport (profile c R Ω) :=
  HasCompactSupport.intro isCompact_Icc fun _ h =>
    profile_eq_zero_of_notMem (fun hx => h (Ioo_subset_Icc_self hx))

theorem integrable_profile (c R Ω : ℝ) : Integrable (profile c R Ω) :=
  (continuous_profile c R Ω).integrable_of_hasCompactSupport (hasCompactSupport_profile c R Ω)

theorem integrable_abs_profile (c R Ω : ℝ) : Integrable (fun x => |profile c R Ω x|) :=
  (integrable_profile c R Ω).abs

theorem support_profile (c : ℝ) (hR : 0 < R) (hΩ : Ω ≠ 0) :
    Function.support (profile c R Ω) = Ioo (c - R) (c + R) := by
  ext x
  rw [Function.mem_support]
  have h := chord_pos c R x
  rw [abs_of_pos hR] at h
  constructor
  · intro hn
    apply h.mp
    exact (Real.sqrt_nonneg _).lt_of_ne' (fun he => hn (by rw [profile, he, mul_zero]))
  · intro hx
    exact mul_ne_zero (mul_ne_zero (by norm_num) hΩ) (h.mpr hx).ne'

theorem tsupport_profile (c : ℝ) (hR : 0 < R) (hΩ : Ω ≠ 0) :
    tsupport (profile c R Ω) = Icc (c - R) (c + R) := by
  rw [tsupport, support_profile c hR hΩ, closure_Ioo (by linarith)]

theorem profile_center (c Ω : ℝ) (hR : 0 < R) : profile c R Ω c = 2 * Ω * R := by
  simp [profile, Real.sqrt_sq hR.le]

/-- Rescale the unit semicircle integral. The formula also covers zero
strength, so no sign or nonvanishing hypothesis on `Ω` is necessary. -/
theorem integral_profile (c Ω : ℝ) (hR : 0 < R) :
    (∫ x, profile c R Ω x) = Real.pi * Ω * R ^ 2 := by
  have hsub (t : ℝ) : profile c R Ω (R * t + c) =
      (2 * Ω * R) * Real.sqrt (1 - t ^ 2) := by
    have hsq : R ^ 2 - (R * t + c - c) ^ 2 = R ^ 2 * (1 - t ^ 2) := by ring
    rw [profile, hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hR.le, ← mul_assoc]
  have h := intervalIntegral.integral_comp_mul_add (a := -1) (b := 1) (profile c R Ω) hR.ne' c
  simp_rw [hsub] at h
  rw [intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq,
    show R * -1 + c = c - R by ring, show R * 1 + c = c + R by ring,
    intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
      profile_eq_zero_of_notMem (by simpa only [abs_of_pos hR] using hx)), smul_eq_mul] at h
  rw [← mul_right_inj' (inv_ne_zero hR.ne'), ← h]
  field_simp

theorem integral_abs_profile (c Ω : ℝ) (hR : 0 < R) :
    (∫ x, |profile c R Ω x|) = Real.pi * |Ω| * R ^ 2 := by
  simp_rw [abs_profile]
  exact integral_profile c _ hR

theorem ellipseDensity_nonneg (c : ℝ) (hΩ : 0 ≤ Ω) (hR : 0 < R) (he : 0 < e) (p : Plane) :
    0 ≤ ellipseDensity c R e Ω p := by
  by_cases hp : p ∈ ellipseSet c R e
  · rw [ellipseDensity_of_mem hp]; positivity
  · rw [ellipseDensity_of_notMem hp]

theorem ellipseDensity_nonpos (c : ℝ) (hΩ : Ω ≤ 0) (hR : 0 < R) (he : 0 < e) (p : Plane) :
    ellipseDensity c R e Ω p ≤ 0 := by
  by_cases hp : p ∈ ellipseSet c R e
  · rw [ellipseDensity_of_mem hp]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hΩ hR.le) he.le
  · rw [ellipseDensity_of_notMem hp]

theorem abs_ellipseDensity (c Ω : ℝ) (hR : 0 < R) (he : 0 < e) (p : Plane) :
    |ellipseDensity c R e Ω p| = ellipseDensity c R e |Ω| p := by
  by_cases hp : p ∈ ellipseSet c R e
  · rw [ellipseDensity_of_mem hp, ellipseDensity_of_mem hp, abs_div, abs_mul, abs_of_pos hR,
      abs_of_pos he]
  · rw [ellipseDensity_of_notMem hp, ellipseDensity_of_notMem hp, abs_zero]

theorem integral_ellipseDensity (c Ω : ℝ) (hR : 0 < R) (he : 0 < e) :
    (∫ p, ellipseDensity c R e Ω p) = Real.pi * Ω * R ^ 2 := by
  have h₁ := areaEval_ellipseDensity c Ω hR he (fun _ => 1)
  have h₂ := disk_horizontal_marginal c Ω hR (continuous_const (y := (1 : ℝ)))
  simp only [areaEval, mul_one] at h₁ h₂
  exact h₁.trans (h₂.trans (integral_profile c Ω hR))

theorem integral_abs_ellipseDensity (c Ω : ℝ) (hR : 0 < R) (he : 0 < e) :
    (∫ p, |ellipseDensity c R e Ω p|) = Real.pi * |Ω| * R ^ 2 := by
  simp_rw [abs_ellipseDensity c Ω hR he]
  exact integral_ellipseDensity c _ hR he

/-- Testing against the difference itself distinguishes two continuous
compactly supported densities, first almost everywhere and then everywhere. -/
theorem eq_of_compact_density_tests {f g : ℝ → ℝ} (hf : Continuous f)
    (hf₀ : HasCompactSupport f) (hg : Continuous g) (hg₀ : HasCompactSupport g)
    (h : ∀ u : ℝ → ℝ, IsC0 u → (∫ x, f x * u x) = ∫ x, g x * u x) : f = g := by
  have hd : Continuous (f - g) := hf.sub hg
  have hd₀ := hf₀.sub hg₀
  have htest := h _ (IsC0.of_hasCompactSupport hd hd₀)
  have hi : Integrable (fun x => f x * (f - g) x) :=
    (hf.mul hd).integrable_of_hasCompactSupport hf₀.mul_right
  have hj : Integrable (fun x => g x * (f - g) x) :=
    (hg.mul hd).integrable_of_hasCompactSupport hg₀.mul_right
  have hz : (∫ x, (f - g) x * (f - g) x) = 0 := by
    conv_lhs => enter [2, x]; lhs; rw [Pi.sub_apply]
    simp_rw [sub_mul]
    rw [integral_sub hi hj, htest, sub_self]
  have hn : 0 ≤ fun x => (f - g) x * (f - g) x := fun _ => mul_self_nonneg _
  have hi' : Integrable (fun x => (f - g) x * (f - g) x) :=
    (hd.mul hd).integrable_of_hasCompactSupport hd₀.mul_right
  have hae := (integral_eq_zero_iff_of_nonneg hn hi').mp hz
  refine Measure.eq_of_ae_eq (μ := volume) ?_ hf hg
  filter_upwards [hae] with x hx
  change (f x - g x) * (f x - g x) = 0 at hx
  exact sub_eq_zero.mp (mul_self_eq_zero.mp hx)

/-- The open support fixes both endpoints, and the center value fixes the
signed strength. Only the first profile needs a nonzero strength assumption. -/
theorem profile_params_of_eq {c' R' Ω' : ℝ} (hR : 0 < R) (hR' : 0 < R') (hΩ : Ω ≠ 0)
    (h : profile c R Ω = profile c' R' Ω') : c = c' ∧ R = R' ∧ Ω = Ω' := by
  have hΩ' : Ω' ≠ 0 := by
    intro h0
    have hh := congrFun h c
    rw [profile_center c Ω hR, h0, profile, mul_zero, zero_mul] at hh
    exact (mul_ne_zero (mul_ne_zero (by norm_num) hΩ) hR.ne') hh
  have hs : Icc (c - R) (c + R) = Icc (c' - R') (c' + R') := by
    rw [← tsupport_profile c hR hΩ, ← tsupport_profile c' hR' hΩ', h]
  have h₁ := (Icc_subset_Icc_iff (show c - R ≤ c + R by linarith)).mp hs.subset
  have h₂ := (Icc_subset_Icc_iff (show c' - R' ≤ c' + R' by linarith)).mp hs.symm.subset
  have hc : c = c' := by linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  have hr : R = R' := by linarith [h₁.1, h₂.1]
  subst c' R'
  refine ⟨rfl, rfl, ?_⟩
  have hh := congrFun h c
  rw [profile_center c Ω hR, profile_center c Ω' hR] at hh
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) (mul_right_cancel₀ hR.ne' hh)

theorem profile_unique {c' R' Ω' : ℝ} (hR : 0 < R) (hR' : 0 < R') (hΩ : Ω ≠ 0)
    (h : ∀ f : ℝ → ℝ, IsC0 f → (∫ x, profile c R Ω x * f x) = ∫ x, profile c' R' Ω' x * f x) :
    c = c' ∧ R = R' ∧ Ω = Ω' :=
  profile_params_of_eq hR hR' hΩ (eq_of_compact_density_tests
    (continuous_profile _ _ _) (hasCompactSupport_profile _ _ _)
    (continuous_profile _ _ _) (hasCompactSupport_profile _ _ _) h)

end VortexSheets
