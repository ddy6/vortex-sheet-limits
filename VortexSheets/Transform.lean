import VortexSheets.LineBasic
import Mathlib.Analysis.Complex.Basic

/-!
# Complex tests of a finite signed line measure
-/

noncomputable section
namespace VortexSheets.LineData
open MeasureTheory Filter Topology

variable {X : Type} [MeasurableSpace X] (l : LineData X)

/-- The signed circulation does not need to be nonzero a priori. -/
def circulation : ℝ := l.eval (fun _ => 1)

def cEval (g : ℝ → ℂ) : ℂ := ∫ x, l.weight x • g (l.coord x) ∂l.base

def resolvent (z : ℂ) (x : ℝ) : ℂ := (z - (x : ℂ))⁻¹

def G (z : ℂ) : ℂ := l.cEval (resolvent z)

def Quadratic (b Ω : ℝ) : Prop :=
  ∀ z : ℂ, 0 < z.im → l.G z ^ 2 = (4 * Real.pi : ℂ) *
    (((b : ℂ) + Ω * z) * l.G z - Ω * (l.circulation : ℂ))

end VortexSheets.LineData
