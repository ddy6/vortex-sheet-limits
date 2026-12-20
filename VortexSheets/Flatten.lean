import VortexSheets.FlattenEstimates
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
open scoped ContDiff Topology NNReal
open Filter Metric Set

/-!
# Simultaneous affine flattening at finitely many points

For each compactly supported smooth test, a compact set and a gradient Lipschitz
constant work for all finite point sets and all positive tolerances. We take a
single sufficiently small radius for the points. Disjointness makes the sum of
corrections locally equal to one correction or zero, so the derivative bounds
do not grow with the size of the finite set.
-/

noncomputable section
namespace VortexSheets
namespace Flatten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Strict separation also keeps the boundaries of the closed balls disjoint. -/
def Separated (s : Finset E) (r : ℝ) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → r + r < dist a b

omit [NormedSpace ℝ E] in
theorem small_radius (s : Finset E) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ c * r ≤ ε ∧ Separated s r := by
  have hsep : ∀ᶠ r in 𝓝 (0 : ℝ), Separated s r := by
    unfold Separated
    refine (eventually_all_finset s).2 fun a _ => (eventually_all_finset s).2 fun b _ => ?_
    by_cases he : a = b
    · exact Eventually.of_forall fun _ h => (h he).elim
    have h : ∀ᶠ r in 𝓝 (0 : ℝ), r + r < dist a b :=
      (continuousAt_id.add continuousAt_id).eventually_lt continuousAt_const
        (by simpa using dist_pos.mpr he)
    exact h.mono fun _ hr _ => hr
  have hsmall : ∀ᶠ r in 𝓝 (0 : ℝ), c * r < ε :=
    (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const
      (by simpa using hε)
  have hall := ((eventually_lt_nhds zero_lt_one).and (hsmall.and hsep)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))
  have hp : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hr₁, hc, hs⟩ := (hp.and hall).exists
  exact ⟨r, hr, hr₁.le, hc.le, hs⟩

def total (s : Finset E) (u : E → E → ℝ) (x : E) := ∑ a ∈ s, u a x

variable {s : Finset E} {r : ℝ} {u : E → E → ℝ}

omit [NormedSpace ℝ E] in
theorem local_zero (hu : ∀ a x, x ∉ closedBall a r → u a x = 0) (x : E) :
    ∀ᶠ z in 𝓝 x, ∀ a ∈ s, x ∉ closedBall a r → u a z = 0 := by
  refine (eventually_all_finset s).2 fun a _ => ?_
  by_cases ha : x ∈ closedBall a r
  · exact Eventually.of_forall fun _ hx => (hx ha).elim
  have h : ∀ᶠ z in 𝓝 x, z ∉ closedBall a r := isClosed_closedBall.isOpen_compl.mem_nhds ha
  exact h.mono fun z hz _ => hu a z hz

omit [NormedSpace ℝ E] in
theorem local_single (hs : Separated s r) (hu : ∀ a x, x ∉ closedBall a r → u a x = 0)
    {a x : E} (ha : a ∈ s) (hx : x ∈ closedBall a r) :
    total s u =ᶠ[𝓝 x] u a := by
  filter_upwards [local_zero (s := s) hu x] with z hz
  refine Finset.sum_eq_single_of_mem a ha fun b hb hba => hz b hb ?_
  intro hxb
  have hax : dist a x ≤ r := (dist_comm _ _).trans_le (mem_closedBall.mp hx)
  exact (hs a ha b hb hba.symm).not_ge
    ((dist_triangle a x b).trans (add_le_add hax (mem_closedBall.mp hxb)))

theorem total_bounds (hs : Separated s r) (hu : ∀ a x, x ∉ closedBall a r → u a x = 0)
    {ε L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (hb : ∀ a x, x ∈ closedBall a r → ‖u a x‖ ≤ ε ∧ ‖fderiv ℝ (u a) x‖ ≤ ε ∧
      ‖fderiv ℝ (fderiv ℝ (u a)) x‖ ≤ L) (x : E) :
    ‖total s u x‖ ≤ ε ∧ ‖fderiv ℝ (total s u) x‖ ≤ ε ∧
      ‖fderiv ℝ (fderiv ℝ (total s u)) x‖ ≤ L := by
  by_cases hx : ∃ a ∈ s, x ∈ closedBall a r
  · obtain ⟨a, ha, hxa⟩ := hx
    have h := local_single hs hu ha hxa
    rw [h.eq_of_nhds, h.fderiv_eq, h.fderiv.fderiv_eq]
    exact hb a x hxa
  · have h : total s u =ᶠ[𝓝 x] 0 := by
      filter_upwards [local_zero (s := s) hu x] with z hz
      exact Finset.sum_eq_zero fun a ha => hz a ha fun ha' => hx ⟨a, ha, ha'⟩
    rw [h.eq_of_nhds, h.fderiv_eq, h.fderiv.fderiv_eq]
    simp only [fderiv_zero, Pi.zero_apply, norm_zero]
    exact ⟨hε, hε, (norm_zero (E := E →L[ℝ] E →L[ℝ] ℝ)).trans_le hL⟩

theorem correction_zero {b : E → ℝ} (hb : ∀ z, 1 ≤ ‖z‖ → b z = 0) (φ : E → ℝ)
    (hr : 0 < r) (a x : E) (hx : x ∉ closedBall a r) : correction b φ r a x = 0 := by
  have h : 1 ≤ ‖scale a r x‖ := by
    rw [scale, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul,
      le_div_iff₀ hr, one_mul]
    exact (lt_of_not_ge (mt mem_closedBall_iff_norm.mpr hx)).le
  simp only [correction, Function.comp_apply, hb _ h, zero_mul]

theorem common_support {φ b : E → ℝ} {R : ℝ}
    (hR : tsupport φ ⊆ closedBall 0 R) (hr : r ≤ 1)
    (hu : ∀ a x, x ∉ closedBall a r → correction b φ r a x = 0) (s : Finset E) :
    tsupport (φ + total s (correction b φ r)) ⊆ closedBall 0 (R + 1) := by
  refine closure_minimal ?_ isClosed_closedBall
  intro x hx
  by_contra hout
  have hfar : R + 1 < dist x 0 := lt_of_not_ge (mt mem_closedBall.mpr hout)
  have hxφ : x ∉ tsupport φ := fun h => by linarith [mem_closedBall.mp (hR h)]
  have hzero : total s (correction b φ r) x = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases hxa : x ∈ closedBall a r
    · have ha : a ∉ tsupport φ := by
        intro h
        linarith [dist_triangle x a 0, mem_closedBall.mp hxa, mem_closedBall.mp (hR h)]
      simp [correction, rem, affine, image_eq_zero_of_notMem_tsupport ha,
        image_eq_zero_of_notMem_tsupport hxφ, fderiv_of_notMem_tsupport ℝ ha]
    exact hu a x hxa
  exact hx (by simp only [Pi.add_apply, hzero, image_eq_zero_of_notMem_tsupport hxφ, add_zero])

theorem eventually_affine {φ b : E → ℝ} (h1 : b =ᶠ[𝓝 0] 1) (hr : 0 < r)
    (hs : Separated s r) (hu : ∀ a x, x ∉ closedBall a r → correction b φ r a x = 0)
    {a : E} (ha : a ∈ s) :
    ∀ᶠ x in 𝓝 a, (φ + total s (correction b φ r)) x = affine φ a x ∧
      fderiv ℝ (φ + total s (correction b φ r)) x = fderiv ℝ φ a := by
  have hscale : Tendsto (scale a r) (𝓝 a) (𝓝 0) := by
    simpa only [show scale a r a = 0 by simp [scale]] using
      ((smooth_scale a r).continuous.tendsto a)
  have h : φ + total s (correction b φ r) =ᶠ[𝓝 a] affine φ a := by
    filter_upwards [local_single hs hu ha (mem_closedBall_self hr.le),
      h1.comp_tendsto hscale] with x hx hbx
    change (b ∘ scale a r) x = 1 at hbx
    rw [Pi.add_apply, hx, correction, hbx, one_mul, rem, add_sub_cancel]
  filter_upwards [h, h.fderiv (𝕜 := ℝ)] with x hx hx'
  exact ⟨hx, hx'.trans (D_affine φ a x)⟩

theorem lip_add {φ v : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hv : ContDiff ℝ ∞ v)
    {M L : ℝ} (hM : ∀ x, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ M)
    (hL : ∀ x, ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ L) (hp : 0 ≤ M + L) :
    LipschitzWith ⟨M + L, hp⟩ (fderiv ℝ (φ + v)) := by
  have he : fderiv ℝ (φ + v) = fderiv ℝ φ + fderiv ℝ v :=
    funext fun x => fderiv_add (diff hφ x) (diff hv x)
  rw [he]
  refine lipschitzWith_of_nnnorm_fderiv_le ((diff (smooth_D hφ)).add (diff (smooth_D hv)))
    fun x => NNReal.coe_le_coe.mp ?_
  rw [fderiv_add (diff (smooth_D hφ) x) (diff (smooth_D hv) x)]
  exact (norm_add_le (fderiv ℝ (fderiv ℝ φ) x) (fderiv ℝ (fderiv ℝ v) x)).trans
    (add_le_add (hM x) (hL x))

theorem cutoff [FiniteDimensional ℝ E] :
    ∃ (b : E → ℝ) (B : ℝ), ContDiff ℝ ∞ b ∧ (b =ᶠ[𝓝 0] 1) ∧ (∀ z, 1 ≤ ‖z‖ → b z = 0) ∧
      0 ≤ B ∧ (∀ z, ‖b z‖ ≤ B) ∧ (∀ z, ‖fderiv ℝ b z‖ ≤ B) ∧
      ∀ z, ‖fderiv ℝ (fderiv ℝ b) z‖ ≤ B := by
  let b : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hb : ContDiff ℝ ∞ b := b.contDiff
  have hc := b.hasCompactSupport
  obtain ⟨M₁, h₁, hd⟩ := bound (smooth_D hb).continuous (hc.fderiv ℝ)
  obtain ⟨M₂, h₂, hdd⟩ := bound (smooth_D (smooth_D hb)).continuous ((hc.fderiv ℝ).fderiv ℝ)
  refine ⟨b, 1 + M₁ + M₂, hb, b.eventuallyEq_one, ?_, by positivity, ?_, ?_, ?_⟩
  · intro z hz
    exact b.zero_of_le_dist (by rw [dist_zero_right]; exact hz)
  · intro z
    rw [Real.norm_of_nonneg b.nonneg]
    exact b.le_one.trans (by linarith)
  · exact fun z => (hd z).trans (by linarith)
  · exact fun z => (hdd z).trans (by linarith)

end Flatten

open Flatten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Approximate a test uniformly in value and first derivative by one that is
affine near all the prescribed points. The compact set and gradient Lipschitz
constant are chosen before the finite set and tolerance. -/
theorem exists_affine_flattening [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ (K : Set E) (C : ℝ≥0), IsCompact K ∧
      ∀ (s : Finset E) (ε : ℝ), 0 < ε → ∃ ψ : E → ℝ,
        ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ K ∧
        tsupport (fderiv ℝ ψ) ⊆ K ∧ LipschitzWith C (fderiv ℝ ψ) ∧
        (∀ x, ‖fderiv ℝ ψ x - fderiv ℝ φ x‖ ≤ ε) ∧ (∀ x, ‖ψ x - φ x‖ ≤ ε) ∧
        ∀ a ∈ s, ∀ᶠ x in 𝓝 a, ψ x = φ a + fderiv ℝ φ a (x - a) ∧
          fderiv ℝ ψ x = fderiv ℝ φ a := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨M, hM, hess⟩ := bound (smooth_D (smooth_D hφ)).continuous ((hc.fderiv ℝ).fderiv ℝ)
  obtain ⟨b, B, hb, h1, h0, hB, hb₀, hb₁, hb₂⟩ := cutoff (E := E)
  have hp : 0 ≤ M + 4 * B * M := by positivity
  have hK := isCompact_closedBall (0 : E) (R + 1)
  refine ⟨_, ⟨M + 4 * B * M, hp⟩, hK, ?_⟩
  intro s ε hε
  obtain ⟨r, hr, hr₁, hsmall, hs⟩ := small_radius s (2 * B * M) hε
  let v := total s (correction b φ r)
  have hv : ContDiff ℝ ∞ v :=
    ContDiff.sum (s := s) (f := correction b φ r) fun a _ => smooth_correction hb hφ r a
  have hu := correction_zero h0 φ hr
  have hsupp := common_support hR hr₁ hu s
  have hbounds : ∀ x, ‖v x‖ ≤ ε ∧ ‖fderiv ℝ v x‖ ≤ ε ∧
      ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ 4 * B * M := by
    refine total_bounds hs hu hε.le (by positivity) ?_
    intro a x hx
    obtain ⟨hv₀, hv₁, hv₂⟩ := correction_bounds hb hφ hB hM hb₀ hb₁ hb₂ hess hr hx
    refine ⟨hv₀.trans (le_trans ?_ hsmall), hv₁.trans hsmall, hv₂⟩
    calc
      _ ≤ B * M * r * 1 := by gcongr
      _ ≤ 2 * B * M * r := by nlinarith [show 0 ≤ B * M * r by positivity]
  refine ⟨φ + v, hφ.add hv, hK.of_isClosed_subset (isClosed_tsupport _) hsupp,
    hsupp, (tsupport_fderiv_subset ℝ).trans hsupp,
    lip_add hφ hv hess (fun x => (hbounds x).2.2) hp, ?_, ?_, ?_⟩
  · intro x
    rw [fderiv_add (diff hφ x) (diff hv x), add_sub_cancel_left]
    exact (hbounds x).2.1
  · intro x
    rw [Pi.add_apply, add_sub_cancel_left]
    exact (hbounds x).1
  · exact fun _ ha => eventually_affine h1 hr hs hu ha

/-- For a finite tuple of modified tests, one radius works for all tests at all
centers. In particular each modified gradient is constant throughout each ball. -/
theorem exists_common_affine_radius {ι : Type*} [Finite ι] {φ ψ : ι → E → ℝ} {s : Finset E}
    (h : ∀ i, ∀ a ∈ s, ∀ᶠ x in 𝓝 a,
      ψ i x = φ i a + fderiv ℝ (φ i) a (x - a) ∧ fderiv ℝ (ψ i) x = fderiv ℝ (φ i) a) :
    ∃ r > 0, ∀ i, ∀ a ∈ s, ∀ x ∈ ball a r,
      ψ i x = φ i a + fderiv ℝ (φ i) a (x - a) ∧
      fderiv ℝ (ψ i) x = fderiv ℝ (ψ i) a := by
  have hr : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, ∀ a ∈ s, ∀ x ∈ ball a r,
      ψ i x = φ i a + fderiv ℝ (φ i) a (x - a) ∧
      fderiv ℝ (ψ i) x = fderiv ℝ (ψ i) a := by
    refine eventually_all.2 fun i => (eventually_all_finset s).2 fun a ha => ?_
    obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff_ball.mp (h i a ha)
    filter_upwards [(eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds] with r hr x hx
    obtain ⟨he, he'⟩ := hball x (ball_subset_ball hr.le hx)
    exact ⟨he, he'.trans (hball a (mem_ball_self hd)).2.symm⟩
  have hp : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  exact (hp.and hr).exists

end VortexSheets
