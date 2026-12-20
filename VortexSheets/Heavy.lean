import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Concentration on an ultrafilter

Mark the points whose every open neighborhood eventually carries more than
the chosen threshold of mass. A common mass bound makes this set finite.
Once a compactly supported gradient is constant near each marked point,
one radius works simultaneously at every center for ultrafilter-many indices.
-/

open Filter Set Topology Metric MeasureTheory

noncomputable section
namespace VortexSheets

section Centers

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  (U : Ultrafilter ℕ) (ν : ℕ → Measure X)

/-- Every open neighborhood of a heavy center has mass above the threshold
along the ultrafilter. -/
def heavyCenters (τ : ℝ) : Set X :=
  {x | ∀ V : Set X, IsOpen V → x ∈ V → ∀ᶠ n in (U : Filter ℕ), τ < (ν n).real V}

variable [T2Space X] [OpensMeasurableSpace X] [∀ n, IsFiniteMeasure (ν n)] {M τ : ℝ}

/-- Separate finitely many heavy centers by disjoint open sets, then use one
index at which all of these sets have large mass. -/
theorem card_mul_le_of_subset_heavyCenters (hb : ∀ n, (ν n).real univ ≤ M)
    {s : Finset X} (hs : (s : Set X) ⊆ heavyCenters U ν τ) :
    (s.card : ℝ) * τ ≤ M := by
  obtain ⟨V, hV, hd⟩ := s.finite_toSet.t2_separation
  have hall : ∀ᶠ n in (U : Filter ℕ), ∀ x ∈ s, τ < (ν n).real (V x) :=
    (eventually_all_finset s).mpr fun x hx => hs hx (V x) (hV x).2 (hV x).1
  obtain ⟨n, hn⟩ := hall.exists
  calc
    (s.card : ℝ) * τ = ∑ _x ∈ s, τ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ s, (ν n).real (V x) := Finset.sum_le_sum fun x hx => (hn x hx).le
    _ = (ν n).real (⋃ x ∈ s, V x) :=
      (measureReal_biUnion_finset hd (fun x _ => (hV x).2.measurableSet)).symm
    _ ≤ (ν n).real univ := measureReal_mono (subset_univ _)
    _ ≤ M := hb n

theorem finite_heavyCenters (hb : ∀ n, (ν n).real univ ≤ M) (hτ : 0 < τ) :
    (heavyCenters U ν τ).Finite := by
  by_contra hinf
  obtain ⟨k, hk⟩ := exists_nat_gt (M / τ)
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf k
  have hbound := card_mul_le_of_subset_heavyCenters U ν hb hs
  rw [hcard] at hbound
  exact (not_lt_of_ge hbound) ((div_lt_iff₀ hτ).mp hk)

end Centers

section UniformRadius

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  (U : Ultrafilter ℕ) (ν : ℕ → Measure X) {τ : ℝ}
  {E : Type*} {G : X → E}

/-- A neighborhood of a non-heavy point has small mass along the ultrafilter.
At heavy points use a neighborhood of constancy instead. -/
private theorem exists_good_neighborhood
    (hflat : ∀ x ∈ heavyCenters U ν τ, ∀ᶠ y in 𝓝 x, G y = G x) (x : X) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∀ᶠ n in (U : Filter ℕ), (ν n).real V ≤ τ ∨ ∀ y ∈ V, G y = G x := by
  by_cases hx : x ∈ heavyCenters U ν τ
  · obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp (hflat x hx)
    exact ⟨ball x r, isOpen_ball, mem_ball_self hr,
      Eventually.of_forall fun _ => Or.inr fun _ hy => h (mem_ball.mp hy)⟩
  · change ¬ ∀ V : Set X, IsOpen V → x ∈ V → ∀ᶠ n in (U : Filter ℕ), τ < (ν n).real V at hx
    obtain ⟨V, hV⟩ := not_forall.mp hx
    obtain ⟨ho, hV⟩ := Classical.not_imp.mp hV
    obtain ⟨hmem, hV⟩ := Classical.not_imp.mp hV
    exact ⟨V, ho, hmem, (Ultrafilter.eventually_not.mpr hV).mono
      fun _ hn => Or.inl (le_of_not_gt hn)⟩

variable [∀ n, IsFiniteMeasure (ν n)] [Zero E]

/-- A finite subcover of the support suffices. A ball meeting the support
fits in one member of the cover if its radius is half the Lebesgue number.
On a ball missing the support the function is identically zero. -/
theorem exists_radius_of_flat_heavyCenters (hG : HasCompactSupport G)
    (hflat : ∀ x ∈ heavyCenters U ν τ, ∀ᶠ y in 𝓝 x, G y = G x) :
    ∃ d > 0, ∀ᶠ n in (U : Filter ℕ), ∀ p : X,
      (ν n).real (ball p d) ≤ τ ∨ ∀ q ∈ ball p d, G p = G q := by
  choose V ho hmem hgood using exists_good_neighborhood U ν hflat
  obtain ⟨t, _, hcover⟩ := hG.isCompact.elim_nhds_subcover V
    (fun x _ => (ho x).mem_nhds (hmem x))
  have hcover' : tsupport G ⊆ ⋃ x : t, V x := by
    simpa only [Set.iUnion_subtype] using hcover
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hG.isCompact
    (fun x : t => ho x) hcover'
  have hall : ∀ᶠ n in (U : Filter ℕ), ∀ x ∈ t,
      (ν n).real (V x) ≤ τ ∨ ∀ y ∈ V x, G y = G x :=
    (eventually_all_finset t).mpr fun x _ => hgood x
  refine ⟨δ / 2, half_pos hδ, hall.mono fun n hn p => ?_⟩
  by_cases h : ∃ x ∈ tsupport G, x ∈ ball p (δ / 2)
  · obtain ⟨x, hx, hxp⟩ := h
    obtain ⟨i, hi⟩ := hleb x hx
    have hsub : ball p (δ / 2) ⊆ V i := by
      refine (ball_subset_ball' ?_).trans hi
      rw [dist_comm p x]
      exact (add_le_add le_rfl (mem_ball.mp hxp).le).trans_eq (add_halves δ)
    rcases hn i i.property with hmass | hconst
    · exact Or.inl ((measureReal_mono hsub).trans hmass)
    · exact Or.inr fun q hq =>
        (hconst p (hsub (mem_ball_self (half_pos hδ)))).trans (hconst q (hsub hq)).symm
  · have hz : ∀ q ∈ ball p (δ / 2), G q = 0 := fun q hq =>
      image_eq_zero_of_notMem_tsupport (fun hx => h ⟨q, hx, hq⟩)
    exact Or.inr fun q hq => (hz p (mem_ball_self (half_pos hδ))).trans (hz q hq).symm

/-- The finite exceptional set is chosen before the test. Thus the same set
can be used to flatten any number of gradients. -/
theorem exists_finite_heavy_centers [OpensMeasurableSpace X] {M : ℝ}
    (hb : ∀ n, (ν n).real univ ≤ M) (hτ : 0 < τ) :
    ∃ s : Finset X, ∀ {E : Type} [Zero E] (G : X → E), HasCompactSupport G →
      (∀ x ∈ s, ∀ᶠ y in 𝓝 x, G y = G x) →
      ∃ d > 0, ∀ᶠ n in (U : Filter ℕ), ∀ p : X,
        (ν n).real (ball p d) ≤ τ ∨ ∀ q ∈ ball p d, G p = G q := by
  have hs := finite_heavyCenters U ν hb hτ
  refine ⟨hs.toFinset, ?_⟩
  intro E _ G hG hflat
  exact exists_radius_of_flat_heavyCenters U ν hG (fun x hx => hflat x (hs.mem_toFinset.mpr hx))

end UniformRadius
end VortexSheets
