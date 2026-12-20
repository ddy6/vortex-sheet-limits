import VortexSheets.Charge

/-!
# Diffuse signed data on a line

The real coordinate may parametrize the line in any measurable way. Each
coordinate fiber is null for the parameter measure. In particular, one may
take the identity coordinate and an atomless measure on the real line.
-/

noncomputable section
namespace VortexSheets
open MeasureTheory

/-- A parametrized signed line measure with no atoms in the coordinate. -/
structure LineData (X : Type) [MeasurableSpace X] where
  base : Measure X
  sf : SFinite base
  weight : X → ℝ
  meas : Measurable weight
  integ : Integrable weight base
  coord : X → ℝ
  coordMeas : Measurable coord
  diffuse : ∀ t : ℝ, ∀ᵐ x ∂base, coord x ≠ t

attribute [instance] LineData.sf

namespace LineData

variable {X : Type} [MeasurableSpace X] (l : LineData X)

/-- Integrate a real test against the signed data. -/
def eval (f : ℝ → ℝ) : ℝ := ∫ x, l.weight x * f (l.coord x) ∂l.base

/-- View the line data as a planar charge on the horizontal axis. -/
def charge : Charge X where
  base := l.base
  sf := l.sf
  weight := l.weight
  meas := l.meas
  integ := l.integ
  pos := fun x => (l.coord x, 0)
  posMeas := l.coordMeas.prodMk measurable_const

/-- Some compactly supported continuous test has nonzero integral. -/
def Nonzero : Prop := ∃ f : ℝ → ℝ, Continuous f ∧ HasCompactSupport f ∧ l.eval f ≠ 0

theorem charge_eval (f : Plane → ℝ) :
    l.charge.eval f = l.eval (fun t => f (t, 0)) := rfl

end LineData
end VortexSheets
