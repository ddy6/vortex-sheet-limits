import VortexSheets.Profile
import VortexSheets.LineBasic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Identification on every Borel set

Compactly supported continuous tests determine the signed mass of open sets
by bounded pointwise approximation. Countable additivity and complementation
extend this to the Borel sets, retaining signs throughout.
-/

noncomputable section
namespace VortexSheets
open Set Filter MeasureTheory Topology

/-- Continuous compact tests bounded by one and eventually equal to the open
set's indicator at each point. The cutoff also covers unbounded open sets. -/
private theorem approximate_open_indicator {s : Set ℝ} (hs : IsOpen s) :
    ∃ f : ℕ → ℝ → ℝ, (∀ n, IsC0 (f n)) ∧ (∀ n x, |f n x| ≤ 1) ∧
      ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (s.indicator (fun _ => 1) x)) := by
  obtain ⟨g, hg, hgc, hgb⟩ := hs.exists_smooth_support_eq
  let b : ℕ → ContDiffBump (0 : ℝ) := fun n =>
    ⟨n + 1, n + 2, by positivity, by linarith⟩
  let f := fun (n : ℕ) (x : ℝ) => b n x * min 1 (n * g x)
  have hnonneg : ∀ x, 0 ≤ g x := fun x => (hgb (mem_range_self x)).1
  refine ⟨f, ?_, ?_, ?_⟩
  · intro n
    exact IsC0.of_hasCompactSupport
      ((b n).continuous.mul (continuous_const.min (continuous_const.mul hgc.continuous)))
      ((b n).hasCompactSupport.mul_right (f' := fun x => min 1 (n * g x)))
  · intro n x
    have h : 0 ≤ min 1 (n * g x) := le_min zero_le_one
      (mul_nonneg (Nat.cast_nonneg _) (hnonneg x))
    rw [show f n x = _ from rfl, abs_of_nonneg (mul_nonneg (b n).nonneg h)]
    exact mul_le_one₀ (b n).le_one h (min_le_left _ _)
  · intro x
    apply EventuallyEq.tendsto
    by_cases hx : x ∈ s
    · have hpos : 0 < g x :=
        (hnonneg x).lt_of_ne' (Function.mem_support.mp (hg.symm ▸ hx))
      have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      filter_upwards [ht.eventually (eventually_ge_atTop (dist x 0)),
        ht.eventually (eventually_ge_atTop (1 / g x))] with n hn hn'
      have hm : x ∈ Metric.closedBall 0 (b n).rIn :=
        Metric.mem_closedBall.mpr (hn.trans (le_add_of_nonneg_right zero_le_one))
      simp only [f, (b n).one_of_mem_closedBall hm, one_mul,
        min_eq_left ((div_le_iff₀ hpos).mp hn'), indicator_of_mem hx]
    · have hz : g x = 0 := Function.notMem_support.mp (by rwa [hg])
      exact Eventually.of_forall fun n => by simp [f, hz, hx]

namespace LineData

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (l : LineData X)

theorem eval_indicator_eq_setIntegral {s : Set ℝ} (hs : MeasurableSet s) :
    l.eval (s.indicator (fun _ => 1)) = ∫ x in l.coord ⁻¹' s, l.weight x ∂l.base := by
  rw [eval, ← integral_indicator (hs.preimage l.coordMeas)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : l.coord x ∈ s <;> simp [indicator, hx]

/-- Signed line measures agreeing on continuous tests vanishing at infinity
agree on each Borel set. The two parametrizations may be different. -/
theorem preimage_integral_eq_of_isC0 (l' : LineData Y)
    (h : ∀ f, IsC0 f → l.eval f = l'.eval f) (s : Set ℝ) (hs : MeasurableSet s) :
    (∫ x in l.coord ⁻¹' s, l.weight x ∂l.base) =
      ∫ y in l'.coord ⁻¹' s, l'.weight y ∂l'.base := by
  have hopen : ∀ t : Set ℝ, IsOpen t →
      (∫ x in l.coord ⁻¹' t, l.weight x ∂l.base) =
      ∫ y in l'.coord ⁻¹' t, l'.weight y ∂l'.base := by
    intro t ht
    rw [← l.eval_indicator_eq_setIntegral ht.measurableSet,
      ← l'.eval_indicator_eq_setIntegral ht.measurableSet]
    obtain ⟨f, hf, hb, hlim⟩ := approximate_open_indicator ht
    have hm : ∀ n, Measurable (f n) := fun n => (hf n).1.measurable
    have heq : (fun n => l.eval (f n)) = fun n => l'.eval (f n) := funext fun n => h _ (hf n)
    have h₁ := l.tendsto_eval hm hb hlim
    rw [heq] at h₁
    exact tendsto_nhds_unique h₁ (l'.tendsto_eval hm hb hlim)
  have hall : (∫ x, l.weight x ∂l.base) = ∫ y, l'.weight y ∂l'.base := by
    simpa using hopen univ isOpen_univ
  induction s, hs using MeasurableSet.induction_on_open with
  | isOpen t ht => exact hopen t ht
  | compl t ht ih =>
    rw [preimage_compl, preimage_compl, setIntegral_compl (ht.preimage l.coordMeas) l.integ,
      setIntegral_compl (ht.preimage l'.coordMeas) l'.integ, hall, ih]
  | iUnion f hd hm ih =>
    rw [preimage_iUnion, preimage_iUnion,
      integral_iUnion (fun i => (hm i).preimage l.coordMeas)
        (fun i j hij => Disjoint.preimage l.coord (hd hij)) l.integ.integrableOn,
      integral_iUnion (fun i => (hm i).preimage l'.coordMeas)
        (fun i j hij => Disjoint.preimage l'.coord (hd hij)) l'.integ.integrableOn]
    exact tsum_congr ih

/-- No extra singular part can remain hidden by testing against `C₀`. -/
theorem eval_indicator_profile {c R Ω : ℝ}
    (h : ∀ f : ℝ → ℝ, IsC0 f → l.eval f = ∫ x, profile c R Ω x * f x)
    (s : Set ℝ) (hs : MeasurableSet s) :
    l.eval (s.indicator (fun _ => 1)) = ∫ x in s, profile c R Ω x := by
  let l' := LineData.ofMeasure volume (profile c R Ω) (continuous_profile _ _ _).measurable
    (integrable_profile _ _ _)
  rw [l.eval_indicator_eq_setIntegral hs]
  exact l.preimage_integral_eq_of_isC0 l' h s hs

end LineData
end VortexSheets
