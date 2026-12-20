import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Eliminating the moving frame

The four entries in a row are the coefficients of horizontal translation,
vertical translation, rotation, and the symmetrized quadratic integral Q.
Only the rows must converge. There is no bound on the three frame parameters.
-/

noncomputable section
namespace VortexSheets

abbrev Row := ℝ × ℝ × ℝ × ℝ

variable {ι : Type*}

/-- All test equations use the same instantaneous rigid motion. -/
def compatible (u : ι → Row) : Prop :=
  ∃ a b ω : ℝ, ∀ i, (u i).2.2.2 =
    a * (u i).1 + b * (u i).2.1 + ω * (u i).2.2.1

/-- The three-column minor using the frame coefficients. -/
def frameMinor (r s t : Row) : ℝ :=
  r.1 * (s.2.1 * t.2.2.1 - t.2.1 * s.2.2.1) -
  r.2.1 * (s.1 * t.2.2.1 - t.1 * s.2.2.1) +
  r.2.2.1 * (s.1 * t.2.1 - t.1 * s.2.1)

/-- Cofactor expansion of the four-test determinant along its last column. -/
def frameDet (p q r s : Row) : ℝ :=
  -p.2.2.2 * frameMinor q r s + q.2.2.2 * frameMinor p r s -
    r.2.2.2 * frameMinor p q s + s.2.2.2 * frameMinor p q r

theorem compatible.det_zero {u : ι → Row} (h : compatible u) (i j k l : ι) :
    frameDet (u i) (u j) (u k) (u l) = 0 := by
  obtain ⟨a, b, ω, hu⟩ := h
  unfold frameDet frameMinor
  rw [hu i, hu j, hu k, hu l]
  ring

/-- Closure in the product topology permits different approximants for each
tolerance, including approximants evaluated on different modified tests. -/
theorem det_zero_of_mem_closure {u : ι → Row}
    (h : u ∈ closure {v : ι → Row | compatible v}) (i j k l : ι) :
    frameDet (u i) (u j) (u k) (u l) = 0 := by
  have hc : Continuous (fun v : ι → Row => frameDet (v i) (v j) (v k) (v l)) := by
    unfold frameDet frameMinor
    fun_prop
  exact closure_minimal (fun v hv => compatible.det_zero hv i j k l)
    (isClosed_eq hc (continuous_const (y := (0 : ℝ)))) h

/-- The zero-mass obstruction uses no values of the second through fourth
moments. Only the first moment m and the kernel prefactor κ need be nonzero. -/
theorem det_at_zero_mass (m m₂ m₃ m₄ κ : ℝ) :
    frameDet (m, 0, 0, 0) (0, 0, m, 0) (0, m, m₂, 0) (0, m₃, m₄, κ * m ^ 2)
      = -κ * m ^ 5 := by
  unfold frameDet frameMinor
  ring

end VortexSheets
