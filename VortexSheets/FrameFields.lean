import VortexSheets.Classification
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Convergence of the prescribed frame fields

A convergent triple of rigid motion coefficients gives uniform convergence
on every compact set. Apply this estimate to the frame supplied with each
equilibrium, for any placement of the line.
-/

noncomputable section
namespace VortexSheets
open Filter Topology

variable {a b Ω : ℕ → ℝ}

/-- On a compact set of radius at most M, the field error is bounded
by the translation error plus M times the angular speed error. -/
theorem fields_uniform_of_generators {q : Plane} {ω : ℝ}
    (hv : Tendsto (fun n => (a n, b n, Ω n)) atTop (𝓝 (spinAbout q ω)))
    (K : Set Plane) (hK : IsCompact K) :
    TendstoUniformlyOn (fun n p => (a n, b n) + Ω n • turn p)
      (fun p => ω • turn (p - q)) atTop K := by
  let u : Plane := (ω * q.2, -(ω * q.1))
  have hu : Tendsto (fun n => (a n, b n)) atTop (𝓝 u) :=
    hv.fst_nhds.prodMk_nhds hv.snd_nhds.fst_nhds
  have hω : Tendsto Ω atTop (𝓝 ω) := hv.snd_nhds.snd_nhds
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  have herr : Tendsto (fun n => dist (a n, b n) u + dist (Ω n) ω * M) atTop (𝓝 0) := by
    simpa using (hu.dist (tendsto_const_nhds (x := u))).add
      ((hω.dist (tendsto_const_nhds (x := ω))).mul_const M)
  have heq (p : Plane) : ω • turn (p - q) = u + ω • turn p := by
    ext <;> simp [u, turn] <;> ring
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [herr.eventually (gt_mem_nhds hε)] with n hn
  intro p hp
  rw [heq, dist_comm, dist_eq_norm, add_sub_add_comm, ← sub_smul]
  refine (norm_add_le _ _).trans_lt (lt_of_le_of_lt ?_ hn)
  rw [norm_smul, norm_turn, dist_eq_norm, dist_eq_norm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hM p hp) (norm_nonneg _))

/-- The profile, the circulating mass and compact-uniform convergence
of the original prescribed fields, all for the same c, R and ω. -/
theorem classify_with_frame_fields {X : Type} [MeasurableSpace X]
    {l : LineData X} {T : Rigid} {w : ℕ → Plane → ℝ}
    (hl : l.Nonzero) (hw : WeakLimit w (l.placed T))
    (he : ∀ n, Equilibrium (w n) (a n) (b n) (Ω n)) :
    ∃ c R ω : ℝ, 0 < R ∧ ω ≠ 0 ∧ l.Represents c R ω ∧
      l.circulation = Real.pi * ω * R ^ 2 ∧
      ∀ K : Set Plane, IsCompact K →
        TendstoUniformlyOn (fun n p => (a n, b n) + Ω n • turn p)
          (fun p => ω • turn (p - T.toPlane (c, 0))) atTop K := by
  obtain ⟨c, R, ω, hr, hω, hp, hm, hv⟩ := hl.classify hw he
  exact ⟨c, R, ω, hr, hω, hp, hm, fields_uniform_of_generators hv⟩

end VortexSheets
