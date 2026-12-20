import VortexSheets.TransformBounds
import VortexSheets.Extend

/-!
# The resolvent equation

Apply the real weak identity to real-linear projections of the complex
resolvent. The product factorization is valid off the diagonal and a
coordinate fiber has zero mass. The only scalar moment used is circulation.
-/

noncomputable section
namespace VortexSheets.LineData
open MeasureTheory Filter Topology
open scoped ContDiff

variable {X : Type} [MeasurableSpace X] (l : LineData X) {z : ℂ}
  (A : ℂ →L[ℝ] ℝ)

theorem smooth_resolvent (hz : 0 < z.im) : ContDiff ℝ ∞ (resolvent z) :=
  (contDiff_const.sub Complex.ofRealCLM.contDiff).inv (sub_real_ne hz)

private theorem mul_resolvent (hz : 0 < z.im) (x : ℝ) :
    (x : ℂ) * resolvent z x = z * resolvent z x - 1 := by
  unfold resolvent
  have h := sub_real_ne hz x
  field_simp
  ring

theorem eval_project_mul (hz : 0 < z.im) (c : ℂ) :
    l.eval (fun x => A (c * resolvent z x)) = A (c * l.G z) := by
  have hi := (l.integrable_resolvent hz).const_mul c
  have he := A.integral_comp_comm hi
  rw [integral_const_mul] at he
  simpa only [eval, G, cEval, mul_smul_comm, map_smul, smul_eq_mul] using he

theorem eval_project_resolvent (hz : 0 < z.im) :
    l.eval (fun x => A (resolvent z x)) = A (l.G z) := by
  simpa using l.eval_project_mul A hz 1

theorem eval_project_x_resolvent (hz : 0 < z.im) :
    l.eval (fun x => x * A (resolvent z x)) = A (z * l.G z - l.circulation) := by
  have he (x : ℝ) : x * A (resolvent z x) = A (z * resolvent z x) - A 1 := by
    rw [← smul_eq_mul, ← map_smul, Complex.real_smul, mul_resolvent hz, map_sub]
  have hi : Integrable (fun x => l.weight x * A (z * resolvent z (l.coord x))) l.base := by
    simpa only [mul_smul_comm, map_smul, smul_eq_mul] using
      A.integrable_comp ((l.integrable_resolvent hz).const_mul z)
  simp_rw [he, map_sub, eval, mul_sub]
  rw [integral_sub hi (l.integ.mul_const (A 1)), integral_mul_const]
  have h₁ : A (l.circulation : ℂ) = (∫ x, l.weight x ∂l.base) * A 1 := by
    have hcir : l.circulation = ∫ x, l.weight x ∂l.base := by simp [circulation, eval]
    rw [← hcir, ← smul_eq_mul, ← map_smul, Complex.real_smul, mul_one]
  rw [h₁]
  exact congrArg (· - _) (l.eval_project_mul A hz z)

private theorem divided_project (hz : 0 < z.im) (x t : ℝ) (hne : t ≠ x) :
    dividedKernel (fun y => A (resolvent z y)) x t =
      A (((κ : ℂ) * resolvent z x) * resolvent z t) := by
  have h : ((κ : ℂ) * resolvent z x) * resolvent z t =
      κ • ((x-t)⁻¹ • (resolvent z x - resolvent z t)) := by
    rw [Complex.real_smul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_sub,
      resolvent_sub hz, ← mul_assoc ((x : ℂ) - t)⁻¹, inv_mul_cancel₀, one_mul, mul_assoc]
    exact sub_ne_zero.mpr (fun he => hne (Complex.ofReal_injective he).symm)
  rw [h, map_smul, map_smul, map_sub]
  simp only [dividedKernel, smul_eq_mul, div_eq_mul_inv, mul_comm (x-t)⁻¹]

theorem eval_pair_project (hz : 0 < z.im) :
    l.eval (fun x => l.eval (dividedKernel (fun y => A (resolvent z y)) x)) =
      A ((κ : ℂ) * l.G z ^ 2) := by
  have hi (x : ℝ) : l.eval (dividedKernel (fun y => A (resolvent z y)) x) =
      A (((κ : ℂ) * l.G z) * resolvent z x) := by
    rw [l.eval_congr x (divided_project A hz x), l.eval_project_mul A hz]
    congr 1
    ring
  simp_rw [hi]
  rw [l.eval_project_mul A hz, sq, mul_assoc]

variable {l} {b Ω : ℝ}

theorem Identity.project (h : l.Identity b Ω) (hz : 0 < z.im) :
    A ((κ : ℂ) * l.G z ^ 2) = A (((b : ℂ) + Ω * z) * l.G z - Ω * (l.circulation : ℂ)) := by
  let g := fun x => A (resolvent z x)
  have h₁ (x : ℝ) : |g x| ≤ ‖A‖ * z.im⁻¹ := by
    rw [← Real.norm_eq_abs]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_resolvent_le hz _) (norm_nonneg _))
  have h₂ (x : ℝ) : |x * g x| ≤ ‖A‖ * (‖z‖ * z.im⁻¹ + 1) := by
    unfold g
    rw [← Real.norm_eq_abs, ← smul_eq_mul, ← map_smul, Complex.real_smul, mul_resolvent hz]
    refine (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (norm_resolvent_le hz x) (norm_nonneg z)) le_rfl
  have h₃ (x t : ℝ) :
      |g x - g t| ≤ (‖A‖ * (z.im⁻¹ * z.im⁻¹)) * |x-t| := by
    unfold g
    rw [← Real.norm_eq_abs, ← map_sub, resolvent_sub hz, mul_assoc ‖A‖, mul_comm _ |x-t|]
    refine (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [norm_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (norm_resolvent_le hz x) (norm_resolvent_le hz t)
        (norm_nonneg _) (inv_nonneg.mpr hz.le)) (abs_nonneg _)
  have he := h.extend (A.contDiff.comp (smooth_resolvent hz)) h₁ h₂ h₃
  change l.eval (fun x => l.eval (dividedKernel (fun y => A (resolvent z y)) x)) =
      b * l.eval (fun x => A (resolvent z x)) + Ω * l.eval (fun x => x * A (resolvent z x)) at he
  rw [l.eval_pair_project A hz, l.eval_project_resolvent A hz, l.eval_project_x_resolvent A hz] at he
  rw [he, ← smul_eq_mul, ← smul_eq_mul Ω, ← map_smul, ← map_smul, ← map_add,
    Complex.real_smul, Complex.real_smul]
  congr 1
  ring

theorem Identity.quadratic (h : l.Identity b Ω) : l.Quadratic b Ω := by
  intro z hz
  have he : (κ : ℂ) * l.G z ^ 2 = ((b : ℂ) + Ω * z) * l.G z - Ω * (l.circulation : ℂ) := by
    apply Complex.ext
    · exact h.project Complex.reCLM hz
    · exact h.project Complex.imCLM hz
  rw [← he, ← mul_assoc]
  have hκ : (4 * Real.pi : ℂ) * κ = 1 := by
    unfold κ
    push_cast
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    field_simp
  rw [hκ, one_mul]

end VortexSheets.LineData
