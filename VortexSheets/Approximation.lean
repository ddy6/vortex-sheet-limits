import VortexSheets.Flatten
import VortexSheets.RowLimit
import VortexSheets.ChargeBounds
import VortexSheets.Near
import VortexSheets.VariationSmooth

/-!
# Strong approximation of a test row

Fix a filter choosing among arbitrarily late indices. At each mass threshold,
flatten a test at the finitely many heavy centers. Pass the modified test to
the target first. Only after fixing that test do we choose the diagonal cutoff.
The index can vary along the filter and the resulting assertion holds on a tail
of the original sequence.
-/

noncomputable section
namespace VortexSheets
open MeasureTheory Filter Topology Set Metric
open scoped ContDiff NNReal

variable {X : Type} [MeasurableSpace X] {μ : Charge X} {w : ℕ → Plane → ℝ}
  {φ : Plane → ℝ} {M : ℝ}

def cutRow (L : (Plane → ℝ) → ℝ) (δ : ℝ) (φ : Plane → ℝ) : Row :=
  (L (fun p => fderiv ℝ φ p (1,0)), L (fun p => fderiv ℝ φ p (0,1)),
   L (fun p => fderiv ℝ φ p (turn p)), pairEval L (cutInteraction δ φ))

theorem dist_testRow_cutRow (L : (Plane → ℝ) → ℝ) (δ : ℝ) (φ : Plane → ℝ) :
    dist (testRow L φ) (cutRow L δ φ) =
      |pairEval L (interaction φ) - pairEval L (cutInteraction δ φ)| := by
  simp only [testRow, cutRow, Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg (_ : ℝ))]

/-- Each *fixed* positive cutoff gives a continuous observation of the
entire vorticity pair, even on an unbounded domain. -/
theorem WeakLimit.cutRow_tendsto (hw : WeakLimit w μ.eval)
    (hi : ∀ n, Integrable (w n)) (hb : ∀ n, (∫ p, |w n p|) ≤ M)
    {δ : ℝ} (hd : 0 < δ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Tendsto (fun n => cutRow (areaEval (w n)) δ φ) atTop (𝓝 (cutRow μ.eval δ φ)) := by
  have ht := tendsto_product_of_isC0 (F := fun n => areaEval (w n))
    (fun n => areaEval_bound (hi n) (hb n)) hw (isC0_cutInteraction hd hφ hc)
  exact (hw _ (isC0_linear hφ hc (continuous_const (y := (1,0))))).prodMk_nhds
    ((hw _ (isC0_linear hφ hc (continuous_const (y := (0,1))))).prodMk_nhds
      ((hw _ (isC0_linear hφ hc continuous_turn)).prodMk_nhds ht))

theorem cutRow_tendsto (μ : Charge X) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Tendsto (fun δ => cutRow μ.eval δ φ) (𝓝[>] 0) (𝓝 (testRow μ.eval φ)) :=
  tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
    (tendsto_const_nhds.prodMk_nhds (tendsto_pairEval_cut μ hφ hc)))

/-- A single test with uniform regularity and row bounds. -/
theorem exists_controlled_approximation {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ (K : Set Plane) (C : ℝ≥0), IsCompact K ∧
      ∀ {X : Type} [MeasurableSpace X] (μ : Charge X) (w : ℕ → Plane → ℝ),
        WeakLimit w μ.eval → (∀ n, Measurable (w n)) → (∀ n, Integrable (w n)) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ ψ : Plane → ℝ,
          ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ K ∧
          LipschitzWith C (fderiv ℝ ψ) ∧
          (∀ x, ‖ψ x - φ x‖ ≤ ε / 4) ∧
          (∀ x, ‖fderiv ℝ ψ x - fderiv ℝ φ x‖ ≤ ε / 4) ∧
          dist (testRow (areaEval (w n)) ψ) (testRow μ.eval φ) < ε := by
  obtain ⟨K, C, hK, hflat⟩ := exists_affine_flattening hφ hc
  refine ⟨K, C, hK, ?_⟩
  intro X _ μ w hw hm hi ε hε
  obtain ⟨M, hb⟩ := uniform_variation_of_tendsto w hi
    (fun f hf hf₀ => ⟨_, hw f ⟨hf, hf₀⟩⟩)
  rw [eventually_iff, ← le_principal_iff, le_iff_ultrafilter]
  intro U hU
  apply le_principal_iff.mpr
  let t (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have ht (k : ℕ) : 0 < t k := by unfold t; positivity
  choose s hs using fun k => exists_finite_near_control U w hm hi hb (ht k)
  choose ψ hψ hcomp hsupp hsub hlip he hval ha using fun k => hflat (s k) (t k) (ht k)
  have htarg := tendsto_testRow μ hφ hc hψ hK hsub hlip he
  have herr : Tendsto (fun k => M * (κ * (C : ℝ) * t k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := M)).mul
      ((tendsto_const_nhds (x := κ * (C : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat)
  have hε' : 0 < ε / 4 := by positivity
  have htiny : ∀ᶠ k in atTop, t k < ε / 4 :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε')
  obtain ⟨k, htarget, hsmall, htinyk⟩ :=
    ((Metric.tendsto_nhds.mp htarg _ hε').and
      ((herr.eventually (gt_mem_nhds hε')).and htiny)).exists
  have hlocal : ∀ x ∈ s k, ∀ᶠ y in 𝓝 x, fderiv ℝ (ψ k) y = fderiv ℝ (ψ k) x := by
    intro x hx
    have heq := ha k x hx
    exact heq.mono fun y hy => hy.2.trans heq.self_of_nhds.2.symm
  obtain ⟨d, hd, hnear⟩ := hs k (ψ k) C (hψ k) (hcomp k) (hlip k) hlocal
  have hcut := cutRow_tendsto μ (hψ k) (hcomp k)
  have hδpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hδd, htargetcut⟩ := (hδpos.and
    (((eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds).and
      (Metric.tendsto_nhds.mp hcut _ hε'))).exists
  have hseq := hw.cutRow_tendsto hi hb hδ (hψ k) (hcomp k)
  filter_upwards [hnear δ hδ hδd.le, (Metric.tendsto_nhds.mp hseq _ hε').filter_mono hU]
    with n hn hseqn
  refine ⟨ψ k, hψ k, hcomp k, hsupp k, hlip k,
    fun x => (hval k x).trans htinyk.le, fun x => (he k x).trans htinyk.le, ?_⟩
  have hfirst : dist (testRow (areaEval (w n)) (ψ k)) (cutRow (areaEval (w n)) δ (ψ k))
      < ε / 4 := by
    rw [dist_testRow_cutRow]
    exact lt_of_le_of_lt hn hsmall
  exact (dist_triangle _ (cutRow (areaEval (w n)) δ (ψ k)) _).trans_lt (by
    have h₁ := dist_triangle (cutRow (areaEval (w n)) δ (ψ k)) (cutRow μ.eval δ (ψ k))
      (testRow μ.eval φ)
    have h₂ := dist_triangle (cutRow μ.eval δ (ψ k)) (testRow μ.eval (ψ k)) (testRow μ.eval φ)
    linarith)

/-- The modified test may depend on the tolerance and on the late index.
No equilibrium or assumption on the target diagonal is used here. -/
theorem WeakLimit.eventually_approx (hw : WeakLimit w μ.eval)
    (hm : ∀ n, Measurable (w n)) (hi : ∀ n, Integrable (w n))
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      dist (testRow (areaEval (w n)) ψ) (testRow μ.eval φ) < ε := by
  obtain ⟨_, _, _, h⟩ := exists_controlled_approximation hφ hc
  filter_upwards [h μ w hw hm hi ε hε] with n hn
  obtain ⟨ψ, hs, hk, _, _, _, _, hd⟩ := hn
  exact ⟨ψ, hs, hk, hd⟩

end VortexSheets
