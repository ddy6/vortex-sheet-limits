import VortexSheets.Kirchhoff
import VortexSheets.Profile
import VortexSheets.Rigid
import VortexSheets.LineFrame

/-!
# Realization on any oriented line

Transport the explicit Kirchhoff family to an arbitrary Euclidean frame.
The generator of a rotation is expressed in the original coordinates.
-/

noncomputable section
namespace VortexSheets
open MeasureTheory Filter Topology Set

/-- The two components of translation followed by the angular velocity. -/
def spinAbout (p : Plane) (Ω : ℝ) : Generator := (Ω * p.2, -(Ω * p.1), Ω)

def Attainable (L : (Plane → ℝ) → ℝ) : Prop :=
  ∃ (w : ℕ → Plane → ℝ) (a b Ω : ℕ → ℝ),
    (∀ n, Equilibrium (w n) (a n) (b n) (Ω n)) ∧ WeakLimit w L

namespace Rigid
variable (T : Rigid)

/-- Push a velocity generator from line coordinates into the original plane. -/
def pushGenerator (v : Generator) : Generator :=
  let p := T.rotation (v.1, v.2.1) - v.2.2 • turn T.o
  (p.1, p.2, v.2.2)

theorem continuous_pushGenerator : Continuous T.pushGenerator := by
  unfold pushGenerator
  fun_prop

theorem push_pull (a b Ω : ℝ) :
    T.pushGenerator ((T.pullFrame a b Ω).1, (T.pullFrame a b Ω).2, Ω) = (a,b,Ω) := by
  simp only [pushGenerator, pullFrame, Prod.mk.eta, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel_right]

theorem pull_push (v : Generator) :
    T.pullFrame (T.pushGenerator v).1 (T.pushGenerator v).2.1 (T.pushGenerator v).2.2 =
      (v.1, v.2.1) := by
  simp only [pushGenerator, pullFrame, Prod.mk.eta, sub_add_cancel, ContinuousLinearEquiv.symm_apply_apply]

theorem push_rotation (c Ω : ℝ) :
    T.pushGenerator (0, -(Ω * c), Ω) = spinAbout (T.toPlane (c,0)) Ω := by
  ext <;> simp [pushGenerator, spinAbout, toPlane, rotation_apply, turn] <;> ring

def patchSequence (c R Ω : ℝ) (n : ℕ) (p : Plane) : ℝ :=
  ellipseDensity c R (ellipseMinor R n) Ω (T.fromPlane p)

theorem patch_equilibrium (c Ω : ℝ) {R : ℝ} (hR : 0 < R) (n : ℕ) :
    let v := spinAbout (T.toPlane (c,0)) (ellipseSpeed R (ellipseMinor R n) Ω)
    Equilibrium (T.patchSequence c R Ω n) v.1 v.2.1 v.2.2 := by
  rw [← T.push_rotation]
  dsimp only
  apply T.equilibrium_iff.mp
  simp only [patchSequence, fromPlane_toPlane, pull_push]
  exact equilibrium_ellipseDensity c Ω (ellipseMinor_pos hR n) (ellipseMinor_lt hR n)

end Rigid

theorem isC0_axis {f : Plane → ℝ} (hf : IsC0 f) :
    IsC0 (fun x : ℝ => f (x,0)) := by
  refine ⟨hf.1.comp (continuous_id.prodMk continuous_const), ?_⟩
  refine hf.2.comp (f := fun x : ℝ => (x,0)) ?_
  intro s hs
  obtain ⟨K,hK,hKs⟩ := mem_cocompact.mp hs
  refine mem_cocompact.mpr ⟨_, hK.image continuous_fst, ?_⟩
  intro x hx
  exact hKs (show (x,(0 : ℝ)) ∉ K from fun h => hx ⟨_, h, rfl⟩)

namespace LineData
variable {X : Type} [MeasurableSpace X] (l : LineData X) (T : Rigid)

/-- Pushforward of a signed line measure by the chosen affine isometry. -/
def placed (f : Plane → ℝ) : ℝ := l.eval (fun x => f (T.toPlane (x,0)))

def Represents (c R Ω : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, IsC0 f → l.eval f = ∫ x : ℝ, profile c R Ω x * f x

theorem weakLimit_placed_iff {w : ℕ → Plane → ℝ} :
    WeakLimit (fun n p => w n (T.toPlane p)) l.charge.eval ↔ WeakLimit w (l.placed T) := by
  rw [← T.weakLimit_iff (w := w) (L := l.placed T)]
  have hid : (fun f => l.placed T (f ∘ T.fromPlane)) = l.charge.eval := by
    funext f
    simp only [placed, Function.comp_apply, T.fromPlane_toPlane, charge_eval]
  rw [hid]

variable {l} {c R Ω : ℝ}

/-- A concrete witnessing sequence, including the varying angular velocities. -/
theorem Represents.realize (h : l.Represents c R Ω) (hR : 0 < R) :
    WeakLimit (T.patchSequence c R Ω) (l.placed T) := by
  apply (l.weakLimit_placed_iff T).mp
  intro f hf
  simp only [Rigid.patchSequence, Rigid.fromPlane_toPlane, charge_eval, h _ (isC0_axis hf)]
  exact weakLimit_ellipseDensity c Ω hR f hf

theorem Represents.attainable (h : l.Represents c R Ω) (hR : 0 < R) :
    Attainable (l.placed T) := by
  let v := fun n => spinAbout (T.toPlane (c,0)) (ellipseSpeed R (ellipseMinor R n) Ω)
  exact ⟨_, fun n => (v n).1, fun n => (v n).2.1, fun n => (v n).2.2,
    T.patch_equilibrium c Ω hR, h.realize T hR⟩

end LineData
end VortexSheets
