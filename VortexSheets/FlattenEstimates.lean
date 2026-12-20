import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
open scoped ContDiff Topology NNReal
open Set Metric Filter

/-!
# Derivative estimates for affine flattening

Multiplying a first-order Taylor remainder by a rescaled smooth cutoff costs a
bounded amount in the second derivative. The bound here is independent of the
center and scale. All norms are operator norms for the ambient normed space.
-/

noncomputable section
namespace VortexSheets.Flatten

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem smooth_D {f : E → F} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fderiv ℝ f) :=
  hf.fderiv_right (by simp)

theorem diff {f : E → F} (hf : ContDiff ℝ ∞ f) : Differentiable ℝ f :=
  hf.differentiable (by simp)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem bound {f : E → F} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hf.norm.bddAbove_range_of_hasCompactSupport hc.norm
  exact ⟨M, (norm_nonneg _).trans (hM (mem_range_self (0 : E))), fun x => hM (mem_range_self x)⟩

def affine (φ : E → ℝ) (a x : E) := φ a + fderiv ℝ φ a (x - a)

theorem smooth_affine (φ : E → ℝ) (a : E) : ContDiff ℝ ∞ (affine φ a) :=
  contDiff_const.add ((fderiv ℝ φ a).contDiff.comp (contDiff_id.sub contDiff_const))

theorem D_affine (φ : E → ℝ) (a x : E) : fderiv ℝ (affine φ a) x = fderiv ℝ φ a := by
  unfold affine
  rw [fderiv_const_add]
  exact (((fderiv ℝ φ a).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const a)).fderiv).trans
    (by ext; simp)

def rem (φ : E → ℝ) (a x : E) := affine φ a x - φ x

theorem smooth_rem {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (a : E) :
    ContDiff ℝ ∞ (rem φ a) :=
  (smooth_affine φ a).sub hφ

theorem D_rem {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (a : E) :
    fderiv ℝ (rem φ a) = fun x => fderiv ℝ φ a - fderiv ℝ φ x := by
  ext x : 1
  unfold rem
  rw [fderiv_fun_sub (diff (smooth_affine φ a) x) (diff hφ x), D_affine]

theorem rem_bounds {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {M : ℝ} (hM : 0 ≤ M) (hess : ∀ x, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ M)
    {a x : E} {r : ℝ} (hr : 0 < r) (hx : x ∈ closedBall a r) :
    ‖rem φ a x‖ ≤ M * r * r ∧ ‖fderiv ℝ (rem φ a) x‖ ≤ M * r ∧
      ‖fderiv ℝ (fderiv ℝ (rem φ a)) x‖ ≤ M := by
  have hd : ∀ y ∈ closedBall a r, ‖fderiv ℝ (rem φ a) y‖ ≤ M * r := by
    intro y hy
    rw [D_rem hφ, norm_sub_rev]
    apply le_trans (convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => diff (smooth_D hφ) z) (fun z _ => hess z) (mem_univ a) (mem_univ y))
    exact mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hy) hM
  refine ⟨?_, hd x hx, ?_⟩
  · have h := (convex_closedBall a r).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => diff (smooth_rem hφ a) z) hd (mem_closedBall_self hr.le) hx
    rw [show rem φ a a = 0 by simp [rem, affine], sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hx) (mul_nonneg hM hr.le))
  · rw [D_rem hφ, fderiv_const_sub]
    erw [norm_neg (fderiv ℝ (fderiv ℝ φ) x)]
    exact hess x

/-- Translation followed by dilation converts the ball of radius `r` to the unit ball. -/
def scale (a : E) (r : ℝ) (x : E) := r⁻¹ • (x - a)

theorem smooth_scale (a : E) (r : ℝ) : ContDiff ℝ ∞ (scale a r) :=
  contDiff_const.smul (contDiff_id.sub contDiff_const)

theorem D_scale {b : E → F} (hb : ContDiff ℝ ∞ b) (a : E) (r : ℝ) :
    fderiv ℝ (b ∘ scale a r) = fun x => r⁻¹ • fderiv ℝ b (scale a r x) := by
  ext x : 1
  rw [fderiv_comp x (diff hb _) (diff (smooth_scale a r) _)]
  have h : fderiv ℝ (scale a r) x = r⁻¹ • ContinuousLinearMap.id ℝ E :=
    (((hasFDerivAt_id x).sub_const a).const_smul r⁻¹).fderiv
  rw [h]
  ext
  simp

private theorem smul_norm (r : ℝ) (x : F) : ‖r • x‖ = ‖r‖ * ‖x‖ := norm_smul _ _

theorem scale_bounds {b : E → ℝ} (hb : ContDiff ℝ ∞ b)
    {B : ℝ} (hB : ∀ z, ‖fderiv ℝ b z‖ ≤ B) (hBB : ∀ z, ‖fderiv ℝ (fderiv ℝ b) z‖ ≤ B)
    (a x : E) {r : ℝ} (hr : 0 < r) :
    ‖fderiv ℝ (b ∘ scale a r) x‖ ≤ r⁻¹ * B ∧
      ‖fderiv ℝ (fderiv ℝ (b ∘ scale a r)) x‖ ≤ r⁻¹ * (r⁻¹ * B) := by
  have hn : ‖r⁻¹‖ = r⁻¹ := Real.norm_of_nonneg (inv_nonneg.mpr hr.le)
  rw [D_scale hb, norm_smul, hn]
  refine ⟨mul_le_mul_of_nonneg_left (hB _) (inv_nonneg.mpr hr.le), ?_⟩
  have hd := diff ((smooth_D hb).comp (smooth_scale a r)) x
  change ‖fderiv ℝ (fun y => r⁻¹ • (fderiv ℝ b ∘ scale a r) y) x‖ ≤ _
  rw [fderiv_fun_const_smul hd, D_scale (smooth_D hb)]
  let t := fderiv ℝ (fderiv ℝ b) (scale a r x)
  erw [smul_norm r⁻¹ (r⁻¹ • t), smul_norm r⁻¹ t, hn]
  gcongr
  exact hBB _

private theorem smul_add_bound (r : ℝ) (t : E →L[ℝ] F) (c : E →L[ℝ] ℝ) (v : F) :
    ‖r • t + c.smulRight v‖ ≤ ‖r‖ * ‖t‖ + ‖c‖ * ‖v‖ :=
  (norm_add_le (r • t) (c.smulRight v)).trans_eq
    (congrArg₂ (· + ·) (smul_norm r t) (c.norm_smulRight_apply v))

theorem hessian_mul {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (fun z => f z * g z)) x‖ ≤
      (‖f x‖ * ‖fderiv ℝ (fderiv ℝ g) x‖ + ‖fderiv ℝ f x‖ * ‖fderiv ℝ g x‖) +
      (‖g x‖ * ‖fderiv ℝ (fderiv ℝ f) x‖ + ‖fderiv ℝ g x‖ * ‖fderiv ℝ f x‖) := by
  have h : fderiv ℝ (fun z => f z * g z) =
      fun z => f z • fderiv ℝ g z + g z • fderiv ℝ f z :=
    funext fun z => fderiv_fun_mul (diff hf z) (diff hg z)
  have df := diff hf x
  have dg := diff hg x
  have ddf := diff (smooth_D hf) x
  have ddg := diff (smooth_D hg) x
  rw [h, fderiv_fun_add (df.fun_smul ddg) (dg.fun_smul ddf), fderiv_fun_smul df ddg,
    fderiv_fun_smul dg ddf]
  have h₁ := smul_add_bound (f x) (fderiv ℝ (fderiv ℝ g) x) (fderiv ℝ f x) (fderiv ℝ g x)
  have h₂ := smul_add_bound (g x) (fderiv ℝ (fderiv ℝ f) x) (fderiv ℝ g x) (fderiv ℝ f x)
  exact (norm_add_le (f x • fderiv ℝ (fderiv ℝ g) x + (fderiv ℝ f x).smulRight (fderiv ℝ g x))
    (g x • fderiv ℝ (fderiv ℝ f) x + (fderiv ℝ g x).smulRight (fderiv ℝ f x))).trans
    (add_le_add h₁ h₂)

/-- Local modification. The original function plus this correction is its affine
Taylor polynomial wherever the rescaled cutoff is one. -/
def correction (b φ : E → ℝ) (r : ℝ) (a x : E) :=
  (b ∘ scale a r) x * rem φ a x

theorem smooth_correction {b φ : E → ℝ} (hb : ContDiff ℝ ∞ b) (hφ : ContDiff ℝ ∞ φ)
    (r : ℝ) (a : E) : ContDiff ℝ ∞ (correction b φ r a) :=
  (hb.comp (smooth_scale a r)).mul (smooth_rem hφ a)

theorem correction_bounds {b φ : E → ℝ} (hb : ContDiff ℝ ∞ b) (hφ : ContDiff ℝ ∞ φ)
    {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hb₀ : ∀ z, ‖b z‖ ≤ B) (hb₁ : ∀ z, ‖fderiv ℝ b z‖ ≤ B)
    (hb₂ : ∀ z, ‖fderiv ℝ (fderiv ℝ b) z‖ ≤ B)
    (hess : ∀ z, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M)
    {r : ℝ} (hr : 0 < r) {a x : E} (hx : x ∈ closedBall a r) :
    ‖correction b φ r a x‖ ≤ B * M * r * r ∧
    ‖fderiv ℝ (correction b φ r a) x‖ ≤ 2 * B * M * r ∧
    ‖fderiv ℝ (fderiv ℝ (correction b φ r a)) x‖ ≤ 4 * B * M := by
  have hf := hb.comp (smooth_scale a r)
  have hg := smooth_rem hφ a
  have hf₀ : ‖(b ∘ scale a r) x‖ ≤ B := hb₀ _
  obtain ⟨hf₁, hf₂⟩ := scale_bounds hb hb₁ hb₂ a x hr
  obtain ⟨hg₀, hg₁, hg₂⟩ := rem_bounds hφ hM hess hr hx
  unfold correction
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_mul]
    exact (mul_le_mul hf₀ hg₀ (norm_nonneg _) hB).trans_eq (by ring)
  · rw [fderiv_fun_mul (diff hf x) (diff hg x)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    calc
      _ ≤ B * (M * r) + M * r * r * (r⁻¹ * B) := by gcongr
      _ = 2 * B * M * r := by field_simp; ring
  · refine (hessian_mul hf hg x).trans ?_
    calc
      _ ≤ (B * M + (r⁻¹ * B) * (M * r)) +
          (M * r * r * (r⁻¹ * (r⁻¹ * B)) + (M * r) * (r⁻¹ * B)) := by gcongr
      _ = 4 * B * M := by field_simp; ring

end VortexSheets.Flatten
