import VortexSheets.ProfileMeasure
import Mathlib.MeasureTheory.Measure.MutuallySingular

/-!
# Finite signed measures on a line

Take the mutually singular positive and negative parts p and n.
Their sum is the total variation. The measurable set h.nullSet carries
n and is p-null, so the sign is −1 there and +1 on its complement.
-/

noncomputable section
namespace VortexSheets
open MeasureTheory Filter Topology Set

variable {p n : Measure ℝ} (h : p ⟂ₘ n)

/-- The measurable sign for the specified Jordan pair. -/
def jordanSign (x : ℝ) : ℝ := by
  classical
  exact if x ∈ h.nullSet then -1 else 1

theorem jordanSign_measurable : Measurable (jordanSign h) := by
  classical
  exact Measurable.ite h.measurableSet_nullSet measurable_const measurable_const

theorem jordanSign_abs (x : ℝ) : |jordanSign h x| = 1 := by
  unfold jordanSign
  split <;> norm_num

variable [IsFiniteMeasure p] [IsFiniteMeasure n]

theorem jordanSign_integrable : Integrable (jordanSign h) (p + n) :=
  (integrable_const (1 : ℝ)).mono' (jordanSign_measurable h).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs, jordanSign_abs])

variable [NoAtoms (p + n)]

/-- Identity coordinate and the sign density with respect to total variation. -/
def signedLine : LineData ℝ :=
  LineData.ofMeasure (p + n) (jordanSign h) (jordanSign_measurable h) (jordanSign_integrable h)

/-- This evaluator is integration against the difference of the Jordan parts. -/
theorem signedLine_eval {f : ℝ → ℝ} (hf : Integrable f (p + n)) :
    (signedLine h).eval f = (∫ x, f x ∂p) - ∫ x, f x ∂n := by
  have hp : (fun x => jordanSign h x * f x) =ᵐ[p] f := by
    have hnull : ∀ᵐ x ∂p, x ∉ h.nullSet := compl_mem_ae_iff.mpr h.measure_nullSet
    filter_upwards [hnull] with x hx
    simp [jordanSign, hx]
  have hn : (fun x => jordanSign h x * f x) =ᵐ[n] (fun x => -f x) := by
    have hnull : ∀ᵐ x ∂n, x ∈ h.nullSet := mem_ae_iff.mpr h.measure_compl_nullSet
    filter_upwards [hnull] with x hx
    simp [jordanSign, hx]
  change (∫ x, jordanSign h x * f x ∂(p + n)) = _
  rw [integral_add_measure (hf.left_of_add_measure.congr hp.symm)
    (hf.right_of_add_measure.neg.congr hn.symm), integral_congr_ae hp,
    integral_congr_ae hn, integral_neg, sub_eq_add_neg]

/-- Agreement with the signed value on every Borel set. -/
theorem signedLine_indicator {s : Set ℝ} (hs : MeasurableSet s) :
    (signedLine h).eval (s.indicator (fun _ => 1)) = p.real s - n.real s := by
  rw [signedLine_eval h ((integrable_const (1 : ℝ)).indicator hs)]
  simp [integral_indicator_const, hs]

/-- Vanishing on compactly supported continuous tests forces vanishing on C₀. -/
private theorem zero_on_C0 (l : LineData ℝ) (hzero : ¬ l.Nonzero) (f : ℝ → ℝ) (hf : IsC0 f) :
    l.eval f = 0 := by
  obtain ⟨K, hK, htail⟩ := mem_cocompact.mp (Metric.tendsto_nhds.mp hf.2 1 zero_lt_one)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf.1.continuousOn
  have hb : ∀ p, |f p| ≤ max B 1 := by
    intro p
    rw [← Real.norm_eq_abs]
    by_cases hp : p ∈ K
    · exact (hB p hp).trans (le_max_left _ _)
    · rw [← dist_zero_right]
      exact (le_of_lt (htail hp)).trans (le_max_right _ _)
  let b : ℕ → ContDiffBump (0 : ℝ) := fun k =>
    ⟨k + 1, k + 2, by positivity, by linarith⟩
  let g := fun (k : ℕ) (x : ℝ) => b k x * f x
  have hc (k : ℕ) : Continuous (g k) := (b k).continuous.mul hf.1
  have hlim : Tendsto (fun k => l.eval (g k)) atTop (𝓝 (l.eval f)) := by
    refine l.tendsto_eval (B := max B 1) (fun k => (hc k).measurable) ?_ ?_
    · intro k x
      rw [show g k x = b k x * f x from rfl, abs_mul, abs_of_nonneg (b k).nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) (b k).le_one).trans (hb x)
    · intro x
      apply EventuallyEq.tendsto
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (dist x 0))]
        with k hk
      have hx : x ∈ Metric.closedBall 0 (b k).rIn :=
        Metric.mem_closedBall.mpr (hk.trans (le_add_of_nonneg_right zero_le_one))
      simp [g, (b k).one_of_mem_closedBall hx]
  have hg : (fun k => l.eval (g k)) = fun _ => (0 : ℝ) := by
    funext k
    exact by_contra fun hne => hzero ⟨g k, hc k, (b k).hasCompactSupport.mul_right, hne⟩
  rw [hg] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Nonzero signed mass on a Borel set gives the compact-test nonvanishing
hypothesis required by the published classification theorem. -/
theorem signedLine_nonzero {s : Set ℝ} (hs : MeasurableSet s) (hne : p.real s ≠ n.real s) :
    (signedLine h).Nonzero := by
  by_contra hzero
  have htest : ∀ f : ℝ → ℝ, IsC0 f →
      (signedLine h).eval f = ∫ x, profile 0 1 0 x * f x := by
    intro f hf
    simp [zero_on_C0 _ hzero f hf, profile]
  have hi := (signedLine h).eval_indicator_profile htest s hs
  rw [signedLine_indicator h hs] at hi
  exact hne (sub_eq_zero.mp (by simpa [profile] using hi))

end VortexSheets
