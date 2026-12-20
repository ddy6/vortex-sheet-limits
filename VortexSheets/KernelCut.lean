import VortexSheets.Kernel
import VortexSheets.Product

/-!
# A continuous interaction vanishing at infinity

At infinity the uncut kernel already decays. For pairs a bounded distance
apart, both gradients eventually vanish. For pairs far apart the bounded
gradient difference is divided by a growing distance. The cutoff handles
the separate problem of continuity at the diagonal.
-/

noncomputable section
namespace VortexSheets
open Filter Topology Metric Set
open scoped ContDiff

variable {δ : ℝ} {φ : Plane → ℝ}

theorem cutInteraction_zero_near (hδ : 0 < δ) (φ : Plane → ℝ) {p q : Plane}
    (h : dist q p ≤ δ / 2) : cutInteraction δ φ p q = 0 := by
  have h0 : 2 * dist q p / δ - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_iff₀ hδ]
    linarith
  rw [cutInteraction, max_eq_left h0, min_eq_right zero_le_one, zero_mul]

theorem continuous_cutInteraction (hδ : 0 < δ) (hφ : ContDiff ℝ ∞ φ) :
    Continuous (Function.uncurry (cutInteraction δ φ)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨p, q⟩
  by_cases h : p = q
  · subst q
    have hnear : ∀ᶠ z : Plane × Plane in 𝓝 (p, p), dist z.2 z.1 < δ / 2 :=
      (continuous_snd.dist continuous_fst).continuousAt.eventually_lt continuousAt_const
        (by simpa using half_pos hδ)
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    exact hnear.mono fun _ hz => (cutInteraction_zero_near hδ φ hz.le).symm
  · exact (continuous_cutoff δ).continuousAt.mul (continuousAt_interaction hφ h)

theorem cutInteraction_swap (δ : ℝ) (φ : Plane → ℝ) (p q : Plane) :
    cutInteraction δ φ p q = cutInteraction δ φ q p := by
  unfold cutInteraction
  rw [dist_comm p q, interaction_swap φ p q]

/-- The cutoff eventually leaves each fixed pair unchanged, including the diagonal. -/
theorem eventuallyEq_cutInteraction (φ : Plane → ℝ) (p q : Plane) :
    (fun δ => cutInteraction δ φ p q) =ᶠ[𝓝[>] (0 : ℝ)] fun _ => interaction φ p q := by
  by_cases he : p = q
  · subst q
    exact Eventually.of_forall fun δ => by simp [cutInteraction]
  have hp : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  filter_upwards [hp, (eventually_lt_nhds (dist_pos.mpr (Ne.symm he))).filter_mono
    nhdsWithin_le_nhds] with δ hδ hd
  exact cutInteraction_eq hδ φ hd.le

theorem tendsto_cutInteraction (φ : Plane → ℝ) (p q : Plane) :
    Tendsto (fun δ => cutInteraction δ φ p q) (𝓝[>] 0) (𝓝 (interaction φ p q)) :=
  tendsto_const_nhds.congr' (eventuallyEq_cutInteraction φ p q).symm

/-- A nonzero interaction at separation at most `D` confines both arguments
to the `D`-enlargement of a ball containing the gradient support. -/
private theorem both_bounded_of_ne_zero {R D : ℝ} (hD : 0 ≤ D)
    (hR : tsupport (fderiv ℝ φ) ⊆ closedBall 0 R) {p q : Plane}
    (hd : dist p q ≤ D) (hne : interaction φ p q ≠ 0) :
    (p, q) ∈ closedBall (0 : Plane) (R + D) ×ˢ closedBall 0 (R + D) := by
  have h : p ∈ tsupport (fderiv ℝ φ) ∨ q ∈ tsupport (fderiv ℝ φ) := by
    by_contra! h
    exact hne (interaction_eq_zero ((image_eq_zero_of_notMem_tsupport h.1).trans
      (image_eq_zero_of_notMem_tsupport h.2).symm))
  rcases h with hp | hq
  · have hp' := mem_closedBall.mp (hR hp)
    refine ⟨mem_closedBall.mpr (hp'.trans (le_add_of_nonneg_right hD)), mem_closedBall.mpr ?_⟩
    linarith only [hp', hd, dist_comm p q, dist_triangle q p 0]
  · have hq' := mem_closedBall.mp (hR hq)
    refine ⟨mem_closedBall.mpr ?_, mem_closedBall.mpr (hq'.trans (le_add_of_nonneg_right hD))⟩
    linarith only [hq', hd, dist_triangle p q 0]

/-- Decay at infinity does not need a common bound on the support of the vorticities. -/
theorem tendsto_interaction_cocompact (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Tendsto (Function.uncurry (interaction φ)) (cocompact (Plane × Plane)) (𝓝 0) := by
  have hd := hc.fderiv ℝ
  obtain ⟨R, hR⟩ := hd.isCompact.isBounded.subset_closedBall 0
  obtain ⟨M, hM, hbound⟩ := Flatten.bound (Flatten.smooth_D hφ).continuous hd
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨r, hr, hsmall⟩ := exists_pos_mul_lt hε κ
  let D := (M + M) / r
  have hD : 0 ≤ D := by unfold D; positivity
  have hK := isCompact_closedBall (0 : Plane) (R + D)
  refine mem_cocompact.mpr ⟨_, hK.prod hK, ?_⟩
  rintro ⟨p, q⟩ hout
  change dist (interaction φ p q) 0 < ε
  by_cases he : interaction φ p q = 0
  · simpa [he] using hε
  have hfar : D ≤ dist p q :=
    le_of_not_ge fun h => hout (both_bounded_of_ne_zero hD hR h he)
  rw [Real.dist_eq, sub_zero]
  refine lt_of_le_of_lt (abs_interaction_le_of_slope hr.le ?_) hsmall
  have hs := (norm_sub_le (fderiv ℝ φ p) (fderiv ℝ φ q)).trans (add_le_add (hbound p) (hbound q))
  rw [← dist_eq_norm, mul_comm]
  exact hs.trans ((div_le_iff₀ hr).mp hfar)

/-- Joint continuity and decay of the cutoff suffice for weak-* product convergence. -/
theorem isC0_cutInteraction (hδ : 0 < δ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    IsC0 (Function.uncurry (cutInteraction δ φ)) := by
  refine ⟨continuous_cutInteraction hδ hφ, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  refine (Metric.tendsto_nhds.mp (tendsto_interaction_cocompact hφ hc) ε hε).mono ?_
  rintro ⟨p, q⟩ h
  simpa only [Function.uncurry_apply_pair, Real.dist_eq, sub_zero] using
    lt_of_le_of_lt (abs_cutInteraction_le_interaction δ φ p q)
      (show |interaction φ p q| < ε by simpa [Real.dist_eq] using h)

end VortexSheets
