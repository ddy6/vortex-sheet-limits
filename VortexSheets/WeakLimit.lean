import VortexSheets.Approximation
import VortexSheets.Transport

/-!
# Test tables from equilibria

The approximating row for each test comes from the same actual equilibrium
at index n. In particular, no bound on the frame coefficients is needed.
-/

noncomputable section
namespace VortexSheets
open MeasureTheory Filter Topology Set Metric
open scoped ContDiff

theorem Equilibrium.solvesRow {w φ : Plane → ℝ} {a b Ω : ℝ} (h : Equilibrium w a b Ω)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    SolvesRow a b Ω (testRow (areaEval w) φ) :=
  h.symm hφ hc

variable {X : Type} [MeasurableSpace X] {μ : Charge X}
  {w : ℕ → Plane → ℝ} {a b Ω : ℕ → ℝ} {ι : Type*} [Finite ι] {φ : ι → Plane → ℝ}

/-- Simultaneous approximation on a tail. Each modified test uses the actual
frame of that term of the given sequence. -/
theorem WeakLimit.approximate_tests (hw : WeakLimit w μ.eval)
    (he : ∀ n, Equilibrium (w n) (a n) (b n) (Ω n))
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hc : ∀ i, HasCompactSupport (φ i))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ ψ : ι → Plane → ℝ, ∀ i,
      ContDiff ℝ ∞ (ψ i) ∧ HasCompactSupport (ψ i) ∧
      dist (testRow (areaEval (w n)) (ψ i)) (testRow μ.eval (φ i)) < ε ∧
      SolvesRow (a n) (b n) (Ω n) (testRow (areaEval (w n)) (ψ i)) := by
  have h := eventually_all.mpr (fun i => hw.eventually_approx
    (fun n => (he n).measurable) (fun n => (he n).integrable) (hφ i) (hc i) hε)
  filter_upwards [h] with n hn
  choose ψ hs hk hd using hn
  exact ⟨ψ, fun i => ⟨hs i, hk i, hd i, (he n).solvesRow (hs i) (hk i)⟩⟩

/-- In particular the index may be taken arbitrarily far along any prescribed
subsequence. -/
theorem WeakLimit.approximate_subsequence (hw : WeakLimit w μ.eval)
    (he : ∀ n, Equilibrium (w n) (a n) (b n) (Ω n))
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hc : ∀ i, HasCompactSupport (φ i))
    {ε : ℝ} (hε : 0 < ε) {σ : ℕ → ℕ} (hσ : StrictMono σ) (N : ℕ) :
    ∃ k ≥ N, ∃ ψ : ι → Plane → ℝ, ∀ i,
      ContDiff ℝ ∞ (ψ i) ∧ HasCompactSupport (ψ i) ∧
      dist (testRow (areaEval (w (σ k))) (ψ i)) (testRow μ.eval (φ i)) < ε ∧
      SolvesRow (a (σ k)) (b (σ k)) (Ω (σ k))
        (testRow (areaEval (w (σ k))) (ψ i)) :=
  ((eventually_ge_atTop N).and
    (hσ.tendsto_atTop.eventually (hw.approximate_tests he hφ hc hε))).exists

theorem WeakLimit.mem_closure_compatible (hw : WeakLimit w μ.eval)
    (he : ∀ n, Equilibrium (w n) (a n) (b n) (Ω n))
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hc : ∀ i, HasCompactSupport (φ i)) :
    (fun i => testRow μ.eval (φ i)) ∈ closure {u : ι → Row | compatible u} := by
  letI := Fintype.ofFinite ι
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨n, ψ, hψ⟩ := (hw.approximate_tests he hφ hc hε).exists
  refine ⟨fun i => testRow (areaEval (w n)) (ψ i),
    ⟨a n, b n, Ω n, fun i => (hψ i).2.2.2⟩, ?_⟩
  rw [dist_comm]
  exact (dist_pi_lt_iff hε).mpr fun i => (hψ i).2.2.1

end VortexSheets
