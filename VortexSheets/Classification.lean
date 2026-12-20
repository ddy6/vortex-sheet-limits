import VortexSheets.Realization
import VortexSheets.Quadratic
import VortexSheets.Boundary
import VortexSheets.Branch

/-!
# Classification and convergence on an arbitrary straight line

The measure may be signed and its total circulation may initially be zero.
The only exclusion on the support within the line is the absence of atoms.
The converse is a sequence of actual equilibria for the Biot–Savart velocity.
-/

noncomputable section
namespace VortexSheets.LineData
open MeasureTheory Filter Topology

variable {X : Type} [MeasurableSpace X] {l : LineData X} {T : Rigid}
  {w : ℕ → Plane → ℝ} {a b Ω : ℕ → ℝ}

/-- Profile parameters are intrinsic once the line coordinate has been chosen. -/
theorem Represents.unique {c R ω c' R' ω' : ℝ} (h : l.Represents c R ω)
    (h' : l.Represents c' R' ω') (hr : 0 < R) (hr' : 0 < R') (hω : ω ≠ 0) :
    c = c' ∧ R = R' ∧ ω = ω' :=
  profile_unique hr hr' hω fun f hf => (h f hf).symm.trans (h' f hf)

/-- Necessity and convergence of the full sequence of given frames. -/
theorem Nonzero.classify (hl : l.Nonzero) (hw : WeakLimit w (l.placed T))
    (he : ∀ n, Equilibrium (w n) (a n) (b n) (Ω n)) :
    ∃ c R ω : ℝ, 0 < R ∧ ω ≠ 0 ∧ l.Represents c R ω ∧
      l.circulation = Real.pi * ω * R ^ 2 ∧
      Tendsto (fun n => (a n,b n,Ω n)) atTop (𝓝 (spinAbout (T.toPlane (c,0)) ω)) := by
  have haxis := (l.weakLimit_placed_iff T).mpr hw
  obtain ⟨b₀,ω,hv,hi⟩ := hl.limit_frame haxis (fun n => T.equilibrium_iff.mpr (he n))
  obtain ⟨c,R,hr,hω,hb,hm,hs⟩ := hi.quadratic.exists_branch hl.G_nonzero
  refine ⟨c,R,ω,hr,hω,fun _ hf => l.boundary_inversion_isC0 hω hs hf,hm,?_⟩
  rw [hb] at hv
  have hv' := (T.continuous_pushGenerator.tendsto _).comp hv
  simpa only [Function.comp_def, Rigid.push_pull, Rigid.push_rotation] using hv'

/-- No support, speed, sign or energy bounds common to the sequence.
The realization is by the patches in `Rigid.patchSequence`. -/
theorem Nonzero.classification (hl : l.Nonzero) (T : Rigid) :
    Attainable (l.placed T) ↔ ∃ c R ω : ℝ, 0 < R ∧ ω ≠ 0 ∧ l.Represents c R ω := by
  constructor
  · rintro ⟨w,a,b,Ω,he,hw⟩
    obtain ⟨c,R,ω,hr,hω,hp,_⟩ := hl.classify hw he
    exact ⟨c,R,ω,hr,hω,hp⟩
  · rintro ⟨c,R,ω,hr,_,hp⟩
    exact hp.attainable T hr

/-- If the signed profile is specified, every sequence realizing it converges
to the same generator. -/
theorem Nonzero.generator_limit (hl : l.Nonzero) (hw : WeakLimit w (l.placed T))
    (he : ∀ n, Equilibrium (w n) (a n) (b n) (Ω n))
    {c R ω : ℝ} (hr : 0 < R) (hp : l.Represents c R ω) :
    Tendsto (fun n => (a n,b n,Ω n)) atTop (𝓝 (spinAbout (T.toPlane (c,0)) ω)) := by
  obtain ⟨c',R',ω',hr',hω',hp',_,hv⟩ := hl.classify hw he
  obtain ⟨rfl,rfl,rfl⟩ := hp'.unique hp hr' hr hω'
  exact hv

end VortexSheets.LineData
