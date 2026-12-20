import VortexSheets.Charge
import VortexSheets.Frame

/-!
# Test rows and convergence of vorticities

The columns are the two translations, the counterclockwise infinitesimal
rotation, and the quadratic interaction. The same evaluator is used twice
in the last column.
-/

noncomputable section
namespace VortexSheets
open Filter Topology

def testRow (L : (Plane → ℝ) → ℝ) (φ : Plane → ℝ) : Row :=
  (L (fun p => fderiv ℝ φ p (1,0)), L (fun p => fderiv ℝ φ p (0,1)),
   L (fun p => fderiv ℝ φ p (turn p)), pairEval L (interaction φ))

/-- The weak-* topology here uses all continuous functions vanishing at infinity. -/
def WeakLimit (w : ℕ → Plane → ℝ) (L : (Plane → ℝ) → ℝ) : Prop :=
  ∀ f, IsC0 f → Tendsto (fun n => areaEval (w n) f) atTop (𝓝 (L f))

def SolvesRow (a b Ω : ℝ) (r : Row) : Prop :=
  r.2.2.2 = a * r.1 + b * r.2.1 + Ω * r.2.2.1

end VortexSheets
