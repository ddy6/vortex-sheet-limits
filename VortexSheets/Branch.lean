import VortexSheets.BranchQuadratic
import VortexSheets.BranchSign

/-!
# Center, radius and branch of a nonzero line transform
-/

noncomputable section
namespace VortexSheets.LineData

variable {X : Type} [MeasurableSpace X] {l : LineData X} {b Ω : ℝ}

/-- A nontrivial Cauchy transform satisfying the equilibrium quadratic
selects a positive radius and the root with positive imaginary part. -/
theorem Quadratic.exists_branch (h : l.Quadratic b Ω)
    (hg : ∃ z : ℂ, 0 < z.im ∧ l.G z ≠ 0) :
    ∃ c R : ℝ, 0 < R ∧ Ω ≠ 0 ∧ b = -(Ω * c) ∧ l.circulation = Real.pi * Ω * R ^ 2 ∧
      ∀ z : ℂ, 0 < z.im →
        (l.branch c Ω z) ^ 2 = (z - (c : ℂ)) ^ 2 - (R : ℂ) ^ 2 ∧
          0 < (l.branch c Ω z).im := by
  obtain ⟨hΩ, hM⟩ := h.nonzero hg
  let c := -b / Ω
  have hb : b = -(Ω * c) := by
    unfold c
    rw [mul_div_cancel₀ _ hΩ, neg_neg]
  let A := l.circulation / (Real.pi * Ω)
  have hs : ∀ z : ℂ, 0 < z.im →
      (l.branch c Ω z) ^ 2 = (z - (c : ℂ)) ^ 2 - (A : ℂ) :=
    fun _ hz => h.branch_sq hΩ hb hz
  have hd := mul_ne_zero Real.pi_ne_zero hΩ
  have hA : 0 < A := lt_of_le_of_ne (branch_radius_nonneg hs) (div_ne_zero hM hd).symm
  refine ⟨c, Real.sqrt A, Real.sqrt_pos.mpr hA, hΩ, hb, ?_, fun z hz => ?_⟩
  · rw [Real.sq_sqrt hA.le]
    exact (mul_div_cancel₀ _ hd).symm
  · refine ⟨?_, branch_im_pos hΩ hA.le hs hz⟩
    rw [← Complex.ofReal_pow, Real.sq_sqrt hA.le, hs z hz]

end VortexSheets.LineData
