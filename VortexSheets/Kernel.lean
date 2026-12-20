import VortexSheets.FlattenEstimates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Symmetrized planar interaction

The product norm on the plane is the maximum of the coordinate norms. The
denominator of the physical kernel is the squared Euclidean length. Its lower
bound by the squared product norm gives the gradient Lipschitz estimate.
-/

noncomputable section
namespace VortexSheets
open Filter Topology
open scoped NNReal ContDiff

abbrev Plane := ℝ × ℝ

def turn (p : Plane) : Plane := (-p.2, p.1)

def radSq (p : Plane) : ℝ := p.1 ^ 2 + p.2 ^ 2

def κ : ℝ := 1 / (4 * Real.pi)

/-- Symmetrized interaction, with real division giving zero on the diagonal. -/
def interaction (φ : Plane → ℝ) (p q : Plane) : ℝ :=
  κ * (((fderiv ℝ φ p - fderiv ℝ φ q) (turn (p - q))) / radSq (p - q))

/-- Remove interactions below half the cutoff scale and keep them unchanged
at and beyond the cutoff scale. -/
def cutInteraction (δ : ℝ) (φ : Plane → ℝ) (p q : Plane) : ℝ :=
  min 1 (max 0 (2 * dist q p / δ - 1)) * interaction φ p q

theorem κ_pos : 0 < κ := by unfold κ; positivity

theorem κ_nonneg : 0 ≤ κ := κ_pos.le

theorem interaction_eq_zero {φ : Plane → ℝ} {p q : Plane}
    (h : fderiv ℝ φ p = fderiv ℝ φ q) : interaction φ p q = 0 := by
  simp [interaction, h]

@[simp] theorem interaction_diag (φ : Plane → ℝ) (p : Plane) : interaction φ p p = 0 :=
  interaction_eq_zero rfl

theorem cutInteraction_eq_zero {δ : ℝ} {φ : Plane → ℝ} {p q : Plane}
    (h : fderiv ℝ φ p = fderiv ℝ φ q) : cutInteraction δ φ p q = 0 := by
  rw [cutInteraction, interaction_eq_zero h, mul_zero]

theorem cutInteraction_eq {δ : ℝ} (hδ : 0 < δ) (φ : Plane → ℝ) {p q : Plane}
    (h : δ ≤ dist q p) : cutInteraction δ φ p q = interaction φ p q := by
  have h1 : 1 ≤ 2 * dist q p / δ - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hδ]
    linarith
  rw [cutInteraction, min_eq_left (le_max_of_le_right h1), one_mul]

@[simp] theorem turn_neg (p : Plane) : turn (-p) = -turn p := rfl

@[simp] theorem radSq_neg (p : Plane) : radSq (-p) = radSq p := by
  simp [radSq]

theorem continuous_turn : Continuous turn :=
  continuous_snd.neg.prodMk continuous_fst

theorem continuous_radSq : Continuous radSq :=
  (continuous_fst.pow 2).add (continuous_snd.pow 2)

@[simp] theorem norm_turn (p : Plane) : ‖turn p‖ = ‖p‖ := by
  rw [turn, Prod.norm_mk, norm_neg, max_comm, Prod.norm_def p]

theorem sq_norm_le_radSq (p : Plane) : ‖p‖ ^ 2 ≤ radSq p := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, radSq]
  rcases max_choice |p.1| |p.2| with h | h
  · rw [h, sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [h, sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)

theorem radSq_nonneg (p : Plane) : 0 ≤ radSq p :=
  (sq_nonneg _).trans (sq_norm_le_radSq p)

theorem radSq_pos {p : Plane} (hp : p ≠ 0) : 0 < radSq p :=
  (sq_pos_of_pos (norm_pos_iff.mpr hp)).trans_le (sq_norm_le_radSq p)

theorem interaction_swap (φ : Plane → ℝ) (p q : Plane) :
    interaction φ p q = interaction φ q p := by
  unfold interaction
  rw [← neg_sub p q, ← neg_sub (fderiv ℝ φ p) (fderiv ℝ φ q), turn_neg, radSq_neg,
    ContinuousLinearMap.neg_apply, map_neg, neg_neg]

variable {φ : Plane → ℝ} {C : ℝ≥0}

theorem exists_lipschitz_fderiv (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ≥0, LipschitzWith C (fderiv ℝ φ) := by
  obtain ⟨M, hM, h⟩ := Flatten.bound (Flatten.smooth_D (Flatten.smooth_D hφ)).continuous
    ((hc.fderiv ℝ).fderiv ℝ)
  exact ⟨⟨M, hM⟩, lipschitzWith_of_nnnorm_fderiv_le (Flatten.diff (Flatten.smooth_D hφ))
    (fun x => NNReal.coe_le_coe.mp (h x))⟩

/-- Pointwise control by any bound on the slope of the gradient between
the two arguments. No differentiability assumption is needed here. -/
theorem abs_interaction_le_of_slope {D : ℝ} (hD : 0 ≤ D) {p q : Plane}
    (h : ‖fderiv ℝ φ p - fderiv ℝ φ q‖ ≤ D * ‖p - q‖) :
    |interaction φ p q| ≤ κ * D := by
  by_cases he : p = q
  · rw [he, interaction_diag, abs_zero]
    exact mul_nonneg κ_nonneg hD
  have hpos := radSq_pos (sub_ne_zero.mpr he)
  rw [interaction, abs_mul, abs_of_nonneg κ_nonneg, abs_div, abs_of_pos hpos]
  refine mul_le_mul_of_nonneg_left ((div_le_iff₀ hpos).mpr ?_) κ_nonneg
  rw [← Real.norm_eq_abs]
  refine ((fderiv ℝ φ p - fderiv ℝ φ q).le_opNorm _).trans ?_
  rw [norm_turn]
  calc
    _ ≤ D * ‖p - q‖ * ‖p - q‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ = D * ‖p - q‖ ^ 2 := by rw [sq, mul_assoc]
    _ ≤ D * radSq (p - q) := mul_le_mul_of_nonneg_left (sq_norm_le_radSq _) hD

theorem abs_interaction_le (hLip : LipschitzWith C (fderiv ℝ φ)) (p q : Plane) :
    |interaction φ p q| ≤ κ * (C : ℝ) :=
  abs_interaction_le_of_slope C.coe_nonneg (hLip.norm_sub_le p q)

theorem abs_cutInteraction_le_interaction (δ : ℝ) (φ : Plane → ℝ) (p q : Plane) :
    |cutInteraction δ φ p q| ≤ |interaction φ p q| := by
  rw [cutInteraction, abs_mul, abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
  exact mul_le_of_le_one_left (abs_nonneg _) (min_le_left _ _)

theorem abs_cutInteraction_le (δ : ℝ) (hLip : LipschitzWith C (fderiv ℝ φ)) (p q : Plane) :
    |cutInteraction δ φ p q| ≤ κ * (C : ℝ) :=
  (abs_cutInteraction_le_interaction δ φ p q).trans (abs_interaction_le hLip p q)

theorem abs_interaction_sub_cutInteraction_le (δ : ℝ)
    (hLip : LipschitzWith C (fderiv ℝ φ)) (p q : Plane) :
    |interaction φ p q - cutInteraction δ φ p q| ≤ κ * (C : ℝ) := by
  rw [cutInteraction, ← one_sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (sub_le_self _ (le_min zero_le_one (le_max_left _ _)))).trans (abs_interaction_le hLip p q)

private theorem continuous_interaction_num (hφ : ContDiff ℝ ∞ φ) :
    Continuous (fun z : Plane × Plane =>
      (fderiv ℝ φ z.1 - fderiv ℝ φ z.2) (turn (z.1 - z.2))) := by
  have hd := (Flatten.smooth_D hφ).continuous
  exact ((hd.comp continuous_fst).sub (hd.comp continuous_snd)).clm_apply
    (continuous_turn.comp (continuous_fst.sub continuous_snd))

theorem continuousAt_interaction (hφ : ContDiff ℝ ∞ φ) {p q : Plane} (hne : p ≠ q) :
    ContinuousAt (Function.uncurry (interaction φ)) (p, q) :=
  continuousAt_const.mul ((continuous_interaction_num hφ).continuousAt.div
    (continuous_radSq.comp (continuous_fst.sub continuous_snd)).continuousAt
    (radSq_pos (sub_ne_zero.mpr hne)).ne')

theorem measurable_interaction (hφ : ContDiff ℝ ∞ φ) :
    Measurable (Function.uncurry (interaction φ)) :=
  measurable_const.mul ((continuous_interaction_num hφ).measurable.div
    (continuous_radSq.comp (continuous_fst.sub continuous_snd)).measurable)

theorem continuous_cutoff (δ : ℝ) :
    Continuous (fun z : Plane × Plane => min 1 (max 0 (2 * dist z.2 z.1 / δ - 1))) :=
  continuous_const.min (continuous_const.max
    (((continuous_const.mul (continuous_snd.dist continuous_fst)).div_const δ).sub continuous_const))

theorem measurable_cutInteraction (δ : ℝ) (hφ : ContDiff ℝ ∞ φ) :
    Measurable (Function.uncurry (cutInteraction δ φ)) :=
  (continuous_cutoff δ).measurable.mul (measurable_interaction hφ)

theorem tendsto_interaction {ι : Type*} {l : Filter ι} {ψ : ι → Plane → ℝ}
    (h : ∀ x, Tendsto (fun i => fderiv ℝ (ψ i) x) l (𝓝 (fderiv ℝ φ x))) (p q : Plane) :
    Tendsto (fun i => interaction (ψ i) p q) l (𝓝 (interaction φ p q)) := by
  have he : Continuous (fun L : Plane →L[ℝ] ℝ => L (turn (p - q))) :=
    continuous_id.clm_apply continuous_const
  exact tendsto_const_nhds.mul
    (((he.tendsto _).comp ((h p).sub (h q))).div_const (radSq (p - q)))

end VortexSheets
