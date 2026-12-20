import VortexSheets.WeakLimit
import Mathlib.Tactic.FinCases

/-!
# Recovering the actual generators

At rank three the frame is a continuous function of the rows. The approximating
tables use the original frame at every sufficiently late index. This proves
convergence of the whole sequence and gives one equation for every target test.
-/

noncomputable section
namespace VortexSheets
open Filter Topology Set Metric
open scoped ContDiff

abbrev Generator := ℝ × ℝ × ℝ
abbrev Triple := Fin 3 → Row

def minor (u : Triple) : ℝ := frameMinor (u 0) (u 1) (u 2)

private def replaceX (r : Row) : Row := (r.2.2.2, r.2.1, r.2.2.1, 0)
private def replaceY (r : Row) : Row := (r.1, r.2.2.2, r.2.2.1, 0)
private def replaceSpin (r : Row) : Row := (r.1, r.2.1, r.2.2.2, 0)

def recover (u : Triple) : Generator :=
  (minor (replaceX ∘ u) / minor u, minor (replaceY ∘ u) / minor u,
    minor (replaceSpin ∘ u) / minor u)

theorem continuous_minor : Continuous minor := by
  unfold minor frameMinor
  fun_prop

theorem continuousAt_recover {u : Triple} (h : minor u ≠ 0) :
    ContinuousAt recover u := by
  have c₁ : Continuous (fun v : Triple => minor (replaceX ∘ v)) := by
    unfold minor frameMinor replaceX; simp only [Function.comp_apply]; fun_prop
  have c₂ : Continuous (fun v : Triple => minor (replaceY ∘ v)) := by
    unfold minor frameMinor replaceY; simp only [Function.comp_apply]; fun_prop
  have c₃ : Continuous (fun v : Triple => minor (replaceSpin ∘ v)) := by
    unfold minor frameMinor replaceSpin; simp only [Function.comp_apply]; fun_prop
  exact (c₁.continuousAt.div continuous_minor.continuousAt h).prodMk_nhds
    ((c₂.continuousAt.div continuous_minor.continuousAt h).prodMk_nhds
      (c₃.continuousAt.div continuous_minor.continuousAt h))

theorem recover_eq {u : Triple} {a b Ω : ℝ} (hu : minor u ≠ 0)
    (hs : ∀ i, SolvesRow a b Ω (u i)) : recover u = (a,b,Ω) := by
  unfold SolvesRow at hs
  refine Prod.ext ((div_eq_iff hu).2 ?_) (Prod.ext ((div_eq_iff hu).2 ?_) ((div_eq_iff hu).2 ?_))
  all_goals
    simp only [minor, frameMinor, Function.comp_apply, replaceX, replaceY, replaceSpin,
      hs 0, hs 1, hs 2]
    ring

variable {X : Type} [MeasurableSpace X] {μ : Charge X}
  {w : ℕ → Plane → ℝ} {a b Ω : ℕ → ℝ}

/-- No normalization, moment bound, or a priori bound on the generators. -/
theorem WeakLimit.tendsto_generator (hw : WeakLimit w μ.eval)
    (he : ∀ n, Equilibrium (w n) (a n) (b n) (Ω n)) {φ : Fin 3 → Plane → ℝ}
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hc : ∀ i, HasCompactSupport (φ i))
    (hm : minor (fun i => testRow μ.eval (φ i)) ≠ 0) :
    Tendsto (fun n => (a n, b n, Ω n)) atTop
      (𝓝 (recover (fun i => testRow μ.eval (φ i)))) := by
  let u : Triple := fun i => testRow μ.eval (φ i)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hr : ∀ᶠ v in 𝓝 u, minor v ≠ 0 ∧ dist (recover v) (recover u) < ε :=
    ((continuous_minor.tendsto u).eventually (eventually_ne_nhds hm)).and
      (Metric.tendsto_nhds.mp (continuousAt_recover hm) ε hε)
  obtain ⟨δ, hδ, hclose⟩ := Metric.eventually_nhds_iff.mp hr
  filter_upwards [hw.approximate_tests he hφ hc hδ] with n hn
  obtain ⟨ψ, hψ⟩ := hn
  let v : Triple := fun i => testRow (areaEval (w n)) (ψ i)
  obtain ⟨hv, hd⟩ := hclose (y := v) ((dist_pi_lt_iff hδ).mpr fun i => (hψ i).2.2.1)
  rwa [recover_eq hv (fun i => (hψ i).2.2.2)] at hd

theorem isClosed_solution :
    IsClosed {z : Generator × Row | SolvesRow z.1.1 z.1.2.1 z.1.2.2 z.2} := by
  unfold SolvesRow
  apply isClosed_eq <;> fun_prop

theorem WeakLimit.solvesRow_of_tendsto (hw : WeakLimit w μ.eval)
    (he : ∀ n, Equilibrium (w n) (a n) (b n) (Ω n)) {v : Generator}
    (hv : Tendsto (fun n => (a n, b n, Ω n)) atTop (𝓝 v)) {φ : Plane → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    SolvesRow v.1 v.2.1 v.2.2 (testRow μ.eval φ) := by
  suffices (v, testRow μ.eval φ) ∈
      closure {z : Generator × Row | SolvesRow z.1.1 z.1.2.1 z.1.2.2 z.2} by
    rwa [isClosed_solution.closure_eq] at this
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨n, hn, ψ, hs, hk, hd⟩ := ((Metric.tendsto_nhds.mp hv _ hε).and
    (hw.eventually_approx (fun n => (he n).measurable)
      (fun n => (he n).integrable) hφ hc hε)).exists
  refine ⟨((a n,b n,Ω n), testRow (areaEval (w n)) ψ), (he n).solvesRow hs hk, ?_⟩
  rw [dist_comm, Prod.dist_eq]
  exact max_lt hn hd

/-- For a convergent sequence of actual frames the original, unmodified tests
also give convergent interactions. No atomlessness hypothesis is needed. -/
theorem WeakLimit.tendsto_interaction_of_tendsto (hw : WeakLimit w μ.eval)
    (he : ∀ n, Equilibrium (w n) (a n) (b n) (Ω n)) {v : Generator}
    (hv : Tendsto (fun n => (a n, b n, Ω n)) atTop (𝓝 v)) {φ : Plane → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Tendsto (fun n => pairEval (areaEval (w n)) (interaction φ)) atTop
      (𝓝 (pairEval μ.eval (interaction φ))) := by
  have hs := hw.solvesRow_of_tendsto he hv hφ hc
  change Tendsto (fun n => (testRow (areaEval (w n)) φ).2.2.2) atTop
    (𝓝 (testRow μ.eval φ).2.2.2)
  unfold SolvesRow at hs
  rw [hs]
  refine Tendsto.congr' (Eventually.of_forall fun n => ((he n).solvesRow hφ hc).symm) ?_
  exact ((hv.fst_nhds.mul (hw _ (isC0_linear hφ hc (continuous_const (y := (1,0)))))).add
    (hv.snd_nhds.fst_nhds.mul (hw _ (isC0_linear hφ hc (continuous_const (y := (0,1))))))).add
      (hv.snd_nhds.snd_nhds.mul (hw _ (isC0_linear hφ hc continuous_turn)))

end VortexSheets
