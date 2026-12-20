import VortexSheets.TransportBase
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.LinearCombination

/-!
# Oriented rigid coordinates in the plane

The product norm on the plane is not rotation invariant. We use the
Euclidean squared radius in the kernel and the determinant for area.
-/

noncomputable section
namespace VortexSheets
open MeasureTheory
open scoped ContDiff

/-- An origin and a positively oriented orthonormal frame.
The first unit vector has coordinates `(u, v)`. -/
structure Rigid where
  o : Plane
  u : ℝ
  v : ℝ
  unit : u ^ 2 + v ^ 2 = 1

namespace Rigid

variable (T : Rigid)

/-- The linear part of the rigid coordinate map. -/
def rotation : Plane ≃L[ℝ] Plane where
  toFun p := (T.u * p.1 - T.v * p.2, T.v * p.1 + T.u * p.2)
  invFun p := (T.u * p.1 + T.v * p.2, -T.v * p.1 + T.u * p.2)
  left_inv := by
    intro p
    ext <;> dsimp
    · linear_combination p.1 * T.unit
    · linear_combination p.2 * T.unit
  right_inv := by
    intro p
    ext <;> dsimp
    · linear_combination p.1 * T.unit
    · linear_combination p.2 * T.unit
  map_add' := by intro p q; ext <;> simp <;> ring
  map_smul' := by intro c p; ext <;> simp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem rotation_apply (p : Plane) :
    T.rotation p = (T.u * p.1 - T.v * p.2, T.v * p.1 + T.u * p.2) := rfl

theorem rotation_symm_apply (p : Plane) :
    T.rotation.symm p = (T.u * p.1 + T.v * p.2, -T.v * p.1 + T.u * p.2) := rfl

def toPlane (p : Plane) : Plane := T.o + T.rotation p

def fromPlane (p : Plane) : Plane := T.rotation.symm (p - T.o)

@[simp] theorem fromPlane_toPlane (p : Plane) : T.fromPlane (T.toPlane p) = p := by
  simp [fromPlane, toPlane]

@[simp] theorem toPlane_fromPlane (p : Plane) : T.toPlane (T.fromPlane p) = p := by
  simp [fromPlane, toPlane]

theorem toPlane_sub_toPlane (p q : Plane) :
    T.toPlane p - T.toPlane q = T.rotation (p - q) := by
  simp [toPlane]

theorem smooth_toPlane : ContDiff ℝ ∞ T.toPlane := contDiff_const.add T.rotation.contDiff

theorem smooth_fromPlane : ContDiff ℝ ∞ T.fromPlane :=
  T.rotation.symm.contDiff.comp (contDiff_id.sub contDiff_const)

theorem continuous_toPlane : Continuous T.toPlane := T.smooth_toPlane.continuous

theorem continuous_fromPlane : Continuous T.fromPlane := T.smooth_fromPlane.continuous

def homeomorph : Plane ≃ₜ Plane where
  toFun := T.toPlane
  invFun := T.fromPlane
  left_inv := T.fromPlane_toPlane
  right_inv := T.toPlane_fromPlane
  continuous_toFun := T.continuous_toPlane
  continuous_invFun := T.continuous_fromPlane

theorem det_rotation : LinearMap.det T.rotation.toLinearEquiv.toLinearMap = 1 := by
  have hm : T.rotation.toLinearEquiv.toLinearMap =
      Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
        !![T.u, -T.v; T.v, T.u] := by
    apply LinearMap.ext
    intro p
    rw [Matrix.toLin_finTwoProd_apply]
    change T.rotation p = _
    simp [rotation_apply, sub_eq_add_neg]
  rw [hm, LinearMap.det_toLin, Matrix.det_fin_two]
  simp [← sq, T.unit]

local instance : (volume : Measure Plane).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

theorem measurePreserving_rotation : MeasurePreserving T.rotation volume volume := by
  refine ⟨T.rotation.continuous.measurable, ?_⟩
  have hdet := T.det_rotation
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar volume
    (f := T.rotation.toLinearEquiv.toLinearMap) (hdet.trans_ne one_ne_zero)
  rw [hdet, inv_one, abs_one, ENNReal.ofReal_one, one_smul] at h
  exact h

theorem measurePreserving_toPlane : MeasurePreserving T.toPlane volume volume :=
  (measurePreserving_add_left volume T.o).comp T.measurePreserving_rotation

theorem measurePreserving_fromPlane : MeasurePreserving T.fromPlane volume volume :=
  MeasurePreserving.symm T.homeomorph.toMeasurableEquiv T.measurePreserving_toPlane

theorem integral_toPlane {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Plane → E) :
    (∫ p, f (T.toPlane p)) = ∫ p, f p :=
  T.measurePreserving_toPlane.integral_comp T.homeomorph.measurableEmbedding f

theorem integral_fromPlane {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Plane → E) :
    (∫ p, f (T.fromPlane p)) = ∫ p, f p :=
  T.measurePreserving_fromPlane.integral_comp T.homeomorph.symm.measurableEmbedding f

@[simp] theorem radSq_rotation (p : Plane) : radSq (T.rotation p) = radSq p := by
  simp only [radSq, rotation_apply]
  linear_combination (p.1 ^ 2 + p.2 ^ 2) * T.unit

theorem turn_rotation (p : Plane) : turn (T.rotation p) = T.rotation (turn p) := by
  ext <;> simp [turn, rotation_apply] <;> ring

theorem kernel_rotation (p : Plane) :
    biotSavartKernel (T.rotation p) = T.rotation (biotSavartKernel p) := by
  rw [biotSavartKernel, T.radSq_rotation, T.turn_rotation, biotSavartKernel, map_smul]

/-- Covariance of the velocity in moving coordinates. The integral commutes
with a continuous linear equivalence even outside the integrable case. -/
theorem velocity_pullback (w : Plane → ℝ) (p : Plane) :
    biotSavartVelocity (fun q => w (T.toPlane q)) p =
      T.rotation.symm (biotSavartVelocity w (T.toPlane p)) := by
  apply T.rotation.injective
  rw [T.rotation.apply_symm_apply, biotSavartVelocity, biotSavartVelocity,
    ← T.rotation.integral_comp_comm, ← T.integral_toPlane
      (fun q => w q • biotSavartKernel (T.toPlane p - q))]
  simp only [toPlane_sub_toPlane, kernel_rotation, map_smul]

end Rigid
end VortexSheets
