import VortexSheets.SignedLine
import VortexSheets.FrameFields

/-!
# Straight limits of Euler relative equilibria

Theorem 2 in integral form. The line is x ↦ T(x,0), with signed measure
P − N in this coordinate. Borel-set equality, uniqueness, convergence of
the prescribed motion and a realizing family use the same parameters.
The converse starts with arbitrary parameters and constructs the family.
-/

noncomputable section
namespace VortexSheets
open Filter Topology MeasureTheory Set

variable {P N : Measure ℝ} [IsFiniteMeasure P] [IsFiniteMeasure N]
  [NoAtoms (P + N)] {w : ℕ → Plane → ℝ} {a b Ω : ℕ → ℝ}

private theorem integrable_test {f : ℝ → ℝ} (hf : IsC0 f)
    (ν : Measure ℝ) [IsFiniteMeasure ν] : Integrable f ν := by
  obtain ⟨K, hK, htail⟩ := mem_cocompact.mp (Metric.tendsto_nhds.mp hf.2 1 zero_lt_one)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf.1.continuousOn
  refine (integrable_const (max B 1)).mono' hf.1.aestronglyMeasurable (ae_of_all _ ?_)
  intro x
  by_cases hx : x ∈ K
  · exact (hB x hx).trans (le_max_left _ _)
  · rw [← dist_zero_right]
    exact (le_of_lt (htail hx)).trans (le_max_right _ _)

/-- Theorem 2, necessity. Nonzero signed mass on some Borel set suffices.
The total signed mass need not be assumed nonzero. The frame limit concerns
the entire given sequence and holds uniformly on every compact set. -/
theorem straight_limits (T : Rigid) (hj : P ⟂ₘ N)
    {s : Set ℝ} (hs : MeasurableSet s) (hn : P.real s ≠ N.real s)
    (he : ∀ n, Equilibrium (w n) (a n) (b n) (Ω n))
    (hw : ∀ f : Plane → ℝ, Continuous f → Tendsto f (cocompact Plane) (𝓝 0) →
      Tendsto (fun n => ∫ p, w n p * f p) atTop
        (𝓝 ((∫ x, f (T.toPlane (x,0)) ∂P) - ∫ x, f (T.toPlane (x,0)) ∂N))) :
    ∃ c R ω : ℝ, 0 < R ∧ ω ≠ 0 ∧
      (∀ t : Set ℝ, MeasurableSet t →
        P.real t - N.real t = ∫ x in t, 2 * ω * Real.sqrt (R^2 - (x-c)^2)) ∧
      P.real univ - N.real univ = Real.pi * ω * R ^ 2 ∧
      Tendsto (fun n => (a n,b n,Ω n)) atTop (𝓝 (spinAbout (T.toPlane (c,0)) ω)) ∧
      (∀ K : Set Plane, IsCompact K →
        TendstoUniformlyOn (fun n p => (a n, b n) + Ω n • turn p)
          (fun p => ω • turn (p - T.toPlane (c, 0))) atTop K) ∧
      (∀ c' R' ω' : ℝ, 0 < R' →
        (∀ f : ℝ → ℝ, IsC0 f →
          (∫ x, f x ∂P) - (∫ x, f x ∂N) = ∫ x, profile c' R' ω' x * f x) →
        c = c' ∧ R = R' ∧ ω = ω') ∧
      (∀ n, let v := spinAbout (T.toPlane (c,0)) (ellipseSpeed R (ellipseMinor R n) ω)
            Equilibrium (T.patchSequence c R ω n) v.1 v.2.1 v.2.2) ∧
      (∀ f : Plane → ℝ, IsC0 f →
        Tendsto (fun n => ∫ p, T.patchSequence c R ω n p * f p) atTop
          (𝓝 ((∫ x, f (T.toPlane (x,0)) ∂P) - ∫ x, f (T.toPlane (x,0)) ∂N))) := by
  have H (f : Plane → ℝ) (hf : IsC0 f) :
      (signedLine hj).placed T f =
        (∫ x, f (T.toPlane (x,0)) ∂P) - ∫ x, f (T.toPlane (x,0)) ∂N :=
    signedLine_eval hj (integrable_test (isC0_axis (T.isC0_comp_toPlane hf)) (P + N))
  have hweak : WeakLimit w ((signedLine hj).placed T) := by
    intro f hf
    rw [H f hf]
    exact hw f hf.1 hf.2
  obtain ⟨c,R,ω,hr,hω,hrep,_,hv⟩ := (signedLine_nonzero hj hs hn).classify hweak he
  have hsets (t : Set ℝ) (ht : MeasurableSet t) :
      P.real t - N.real t = ∫ x in t, profile c R ω x := by
    rw [← signedLine_indicator hj ht]
    exact (signedLine hj).eval_indicator_profile hrep t ht
  have hmass := hsets univ MeasurableSet.univ
  rw [setIntegral_univ, integral_profile c ω hr] at hmass
  refine ⟨c,R,ω,hr,hω,hsets,hmass,hv,fields_uniform_of_generators hv,?_,
    T.patch_equilibrium c ω hr,?_⟩
  · intro c' R' ω' hr' heq
    apply hrep.unique (c' := c') (R' := R') (ω' := ω') _ hr hr' hω
    intro f hf
    rw [signedLine_eval hj (integrable_test hf (P + N))]
    exact heq f hf
  · intro f hf
    rw [← H f hf]
    exact hrep.realize T hr f hf

/-- Theorem 2, converse. For any center and positive radius, the explicit
Kirchhoff patches are equilibria and converge to the prescribed profile.
The construction also allows zero spin, which gives the zero measure. -/
theorem straight_limits_converse (T : Rigid) (c ω : ℝ) {R : ℝ} (hR : 0 < R) :
    (∀ n, let v := spinAbout (T.toPlane (c,0)) (ellipseSpeed R (ellipseMinor R n) ω)
          Equilibrium (T.patchSequence c R ω n) v.1 v.2.1 v.2.2) ∧
    WeakLimit (T.patchSequence c R ω)
      (fun f => ∫ x : ℝ, profile c R ω x * f (T.toPlane (x,0))) := by
  refine ⟨T.patch_equilibrium c ω hR, ?_⟩
  apply T.weakLimit_iff.mp
  intro f hf
  simp only [Rigid.patchSequence, Function.comp_apply, Rigid.fromPlane_toPlane]
  exact weakLimit_ellipseDensity c ω hR f hf

end VortexSheets
