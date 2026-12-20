import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith

/-!
# Product convergence against continuous tests vanishing at infinity

An integral may be defined on arbitrary functions, even though its bounds
hold only on continuous tests vanishing at infinity. The slices of a joint
test admit a finite approximation in the uniform norm. This promotes weak-*
convergence to uniform convergence of the inner integrals.
-/

open Filter Topology Set

noncomputable section
namespace VortexSheets

/-- Unbundled continuous real tests vanishing at infinity. -/
def IsC0 {X : Type*} [TopologicalSpace X] (f : X → ℝ) : Prop :=
  Continuous f ∧ Tendsto f (cocompact X) (𝓝 0)

/-- Consequences of a total variation bound that suffice for product convergence. -/
structure C0Bound {X : Type*} [TopologicalSpace X] (L : (X → ℝ) → ℝ) (C : ℝ) : Prop where
  zero : L (fun _ => 0) = 0
  sub_le : ∀ {f g : X → ℝ} {r : ℝ}, IsC0 f → IsC0 g →
    (∀ x, |f x - g x| ≤ r) → |L f - L g| ≤ C * r

section Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {H : X → Y → ℝ} {C : ℝ} {L : (X → ℝ) → ℝ}

theorem IsC0.zero : IsC0 (fun _ : X => (0 : ℝ)) :=
  ⟨continuous_const, tendsto_const_nhds⟩

theorem IsC0.of_hasCompactSupport {f : X → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    IsC0 f :=
  ⟨hf, hs.is_zero_at_infty⟩

/-- A joint test restricts to a test on each vertical slice. -/
theorem IsC0.slice (hH : IsC0 (Function.uncurry H)) (x : X) : IsC0 (H x) := by
  refine ⟨hH.1.comp (continuous_const.prodMk continuous_id), ?_⟩
  apply hH.2.comp (f := fun y => (x, y))
  intro s hs
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.mp hs
  refine mem_cocompact.mpr ⟨_, hK.image continuous_snd, ?_⟩
  intro y hy
  exact hKs (show (x, y) ∉ K from fun h => hy ⟨(x, y), h, rfl⟩)

/-- In the tail of the first variable all the slices are uniformly small. -/
theorem IsC0.small_slices (hH : IsC0 (Function.uncurry H)) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x in cocompact X, ∀ y, dist (H x y) 0 < r := by
  obtain ⟨K, hK, hKr⟩ := mem_cocompact.mp (Metric.tendsto_nhds.mp hH.2 r hr)
  refine mem_cocompact.mpr ⟨_, hK.image continuous_fst, ?_⟩
  intro x hx y
  exact hKr (show (x, y) ∉ K from fun h => hx ⟨(x, y), h, rfl⟩)

theorem C0Bound.dist_le (hb : C0Bound L C) {f g : X → ℝ} {r : ℝ}
    (hf : IsC0 f) (hg : IsC0 g) (h : ∀ x, dist (f x) (g x) ≤ r) :
    dist (L f) (L g) ≤ C * r := by
  simp only [Real.dist_eq] at h ⊢
  exact hb.sub_le hf hg h

/-- A common bound passes to the weak-* limit. -/
theorem C0Bound.of_tendsto {F : ℕ → (X → ℝ) → ℝ} (hb : ∀ n, C0Bound (F n) C)
    (hw : ∀ f, IsC0 f → Tendsto (fun n => F n f) atTop (𝓝 (L f))) :
    C0Bound L C where
  zero := tendsto_nhds_unique (hw _ IsC0.zero)
    (by simpa only [fun n => (hb n).zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
  sub_le hf hg h := le_of_tendsto ((hw _ hf).sub (hw _ hg)).abs
    (Eventually.of_forall fun n => (hb n).sub_le hf hg h)

end Topology

section Metric

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {H : X → Y → ℝ}

/-- A common modulus in the first variable works for every second variable. -/
theorem IsC0.close_slices (hH : IsC0 (Function.uncurry H)) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ ⦃x x' : X⦄, dist x x' < δ → ∀ y, dist (H x y) (H x' y) < r := by
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.mp
    (hH.1.uniformContinuous_of_tendsto_cocompact hH.2) r hr
  refine ⟨δ, hδ, fun x x' h y => hu (a := (x, y)) (b := (x', y)) ?_⟩
  simpa only [Prod.dist_eq, dist_self, max_lt_iff] using And.intro h hδ

/-- Evaluating the slices gives a continuous test vanishing at infinity. -/
theorem C0Bound.eval_slices {L : (Y → ℝ) → ℝ} {C : ℝ} (hb : C0Bound L C)
    (hH : IsC0 (Function.uncurry H)) : IsC0 (fun x => L (H x)) := by
  constructor
  · apply UniformContinuous.continuous
    refine Metric.uniformContinuous_iff.mpr fun ε hε => ?_
    obtain ⟨r, hr, hCr⟩ := exists_pos_mul_lt hε C
    obtain ⟨δ, hδ, h⟩ := hH.close_slices hr
    exact ⟨δ, hδ, fun x x' hxx' => lt_of_le_of_lt
      (hb.dist_le (hH.slice x) (hH.slice x') (fun y => (h hxx' y).le)) hCr⟩
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨r, hr, hCr⟩ := exists_pos_mul_lt hε C
    refine (hH.small_slices hr).mono fun x hx => ?_
    simpa only [hb.zero] using lt_of_le_of_lt
      (hb.dist_le (hH.slice x) IsC0.zero (fun y => (hx y).le)) hCr

/-- A finite uniform approximation of the slice family, including zero for the tail. -/
theorem IsC0.finite_slice_net (hH : IsC0 (Function.uncurry H)) {r : ℝ} (hr : 0 < r) :
    ∃ s : Set (Y → ℝ), s.Finite ∧ (∀ f ∈ s, IsC0 f) ∧
      ∀ x, ∃ f ∈ s, ∀ y, dist (H x y) (f y) < r := by
  obtain ⟨K, hK, htail⟩ := mem_cocompact.mp (hH.small_slices hr)
  obtain ⟨δ, hδ, hnear⟩ := hH.close_slices hr
  obtain ⟨t, _, ht, hcover⟩ := hK.finite_cover_balls hδ
  refine ⟨insert (fun _ => 0) (H '' t), (ht.image H).insert _, ?_, ?_⟩
  · rintro f (rfl | ⟨x, _, rfl⟩)
    · exact IsC0.zero
    · exact hH.slice x
  · intro x
    by_cases hx : x ∈ K
    · obtain ⟨x', hx', hd⟩ := Set.mem_iUnion₂.mp (hcover hx)
      exact ⟨H x', Or.inr ⟨x', hx', rfl⟩, hnear (Metric.mem_ball.mp hd)⟩
    · exact ⟨_, Or.inl rfl, htail hx⟩

/-- Weak-* convergence is uniform over all slices of a fixed joint test. -/
theorem tendstoUniformly_slices_of_isC0 {F : ℕ → (Y → ℝ) → ℝ} {L : (Y → ℝ) → ℝ}
    {C : ℝ} (hb : ∀ n, C0Bound (F n) C)
    (hw : ∀ f, IsC0 f → Tendsto (fun n => F n f) atTop (𝓝 (L f)))
    (hH : IsC0 (Function.uncurry H)) :
    TendstoUniformly (fun n x => F n (H x)) (fun x => L (H x)) atTop := by
  have hL := C0Bound.of_tendsto hb hw
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  obtain ⟨r, hr, hsmall⟩ := exists_pos_mul_lt hε (C + C + 1)
  obtain ⟨s, hs, htests, hnet⟩ := hH.finite_slice_net hr
  have hfinite : ∀ᶠ n in atTop, ∀ g ∈ s, dist (F n g) (L g) < r :=
    (eventually_all_finite hs).mpr fun g hg => Metric.tendsto_nhds.mp (hw g (htests g hg)) r hr
  refine hfinite.mono fun n hn x => ?_
  obtain ⟨g, hg, hclose⟩ := hnet x
  have h₁ := hL.dist_le (hH.slice x) (htests g hg) (fun y => (hclose y).le)
  have h₂ := (hb n).dist_le (hH.slice x) (htests g hg) (fun y => (hclose y).le)
  refine lt_of_le_of_lt (dist_triangle4_right _ _ (L g) (F n g)) ?_
  rw [dist_comm (L g)]
  linarith only [h₁, h₂, hn g hg, hsmall]

/-- The outer integral may also vary. The two sequences of integrals can be
different, as can the spaces on which they act. -/
theorem tendsto_mixed_product_of_isC0
    {F : ℕ → (X → ℝ) → ℝ} {L : (X → ℝ) → ℝ} {C : ℝ}
    {G : ℕ → (Y → ℝ) → ℝ} {M : (Y → ℝ) → ℝ} {D : ℝ}
    (hb : ∀ n, C0Bound (F n) C)
    (hw : ∀ f, IsC0 f → Tendsto (fun n => F n f) atTop (𝓝 (L f)))
    (hb' : ∀ n, C0Bound (G n) D)
    (hw' : ∀ f, IsC0 f → Tendsto (fun n => G n f) atTop (𝓝 (M f)))
    (hH : IsC0 (Function.uncurry H)) :
    Tendsto (fun n => F n (fun x => G n (H x))) atTop (𝓝 (L (fun x => M (H x)))) := by
  have hM := (C0Bound.of_tendsto hb' hw').eval_slices hH
  have houter := hw _ hM
  have hinner := tendstoUniformly_slices_of_isC0 hb' hw' hH
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨r, hr, hsmall⟩ := exists_pos_mul_lt (half_pos hε) C
  refine ((Metric.tendstoUniformly_iff.mp hinner r hr).and
    (Metric.tendsto_nhds.mp houter _ (half_pos hε))).mono fun n hn => ?_
  have hdiff := (hb n).dist_le hM ((hb' n).eval_slices hH) (fun x => (hn.1 x).le)
  refine lt_of_le_of_lt (dist_triangle _ (F n (fun x => M (H x))) _) ?_
  rw [dist_comm _ (F n (fun x => M (H x)))]
  exact add_halves ε ▸ add_lt_add (hdiff.trans_lt hsmall) hn.2

/-- Product convergence for a weak-* convergent sequence with a common bound.
This applies to a continuous cutoff kernel before the cutoff is removed. -/
theorem tendsto_product_of_isC0 {F : ℕ → (X → ℝ) → ℝ} {L : (X → ℝ) → ℝ}
    {C : ℝ} {H : X → X → ℝ} (hb : ∀ n, C0Bound (F n) C)
    (hw : ∀ f, IsC0 f → Tendsto (fun n => F n f) atTop (𝓝 (L f)))
    (hH : IsC0 (Function.uncurry H)) :
    Tendsto (fun n => F n (fun x => F n (H x))) atTop (𝓝 (L (fun x => L (H x)))) :=
  tendsto_mixed_product_of_isC0 hb hw hb hw hH

end Metric
end VortexSheets
