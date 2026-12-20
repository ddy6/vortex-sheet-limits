import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Four polynomial tests on the axis

We only use the restrictions of the tests and their first derivatives near the
sheet. The integral is abstract so that a signed integral can be supplied, with
linearity required only on an admissible class containing all quadratics.
-/

noncomputable section
namespace VortexSheets

/-- Laws used for the integral on the axis. The admissible class can consist of
continuous functions for a compactly supported measure. Changing one value is
harmless for an atomless measure, even if it destroys continuity. -/
structure AxisIntegral where
  eval : (ℝ → ℝ) → ℝ
  admissible : (ℝ → ℝ) → Prop
  const_mem : ∀ c : ℝ, admissible (fun _ => c)
  id_mem : admissible (fun x => x)
  sq_mem : admissible (fun x => x ^ 2)
  add_mem : ∀ {f g}, admissible f → admissible g → admissible (fun x => f x + g x)
  mul_mem : ∀ (c : ℝ) {f}, admissible f → admissible (fun x => c * f x)
  eval_add : ∀ {f g}, admissible f → admissible g →
    eval (fun x => f x + g x) = eval f + eval g
  eval_mul : ∀ (c : ℝ) {f}, admissible f → eval (fun x => c * f x) = c * eval f
  eval_congr : ∀ (t : ℝ) {f g : ℝ → ℝ}, (∀ x, x ≠ t → f x = g x) → eval f = eval g

def AxisIntegral.moment (L : AxisIntegral) (n : ℕ) : ℝ := L.eval (fun x => x ^ n)

inductive AxisTest
  | sq
  | y
  | xy
  | cubeY

namespace AxisTest

def value : AxisTest → ℝ → ℝ → ℝ
  | .sq, x, _ => x ^ 2 / 2
  | .y, _, z => z
  | .xy, x, z => x * z
  | .cubeY, x, z => x ^ 3 * z

def dx : AxisTest → ℝ → ℝ
  | .sq => fun x => x
  | _ => fun _ => 0

def dy : AxisTest → ℝ → ℝ
  | .sq => fun _ => 0
  | .y => fun _ => 1
  | .xy => fun x => x
  | .cubeY => fun x => x ^ 3

/-- Exact expansion at (x,0). The linear coefficient certifies both gradient
components in every direction (u,v). -/
theorem expansion (φ : AxisTest) (x u v : ℝ) :
    ∃ a b c : ℝ, ∀ h : ℝ,
      φ.value (x + h * u) (h * v) =
        φ.value x 0 + h * (u * φ.dx x + v * φ.dy x) +
        h ^ 2 * a + h ^ 3 * b + h ^ 4 * c := by
  cases φ with
  | sq => exact ⟨u ^ 2 / 2, 0, 0, by intro h; simp only [value, dx, dy]; ring⟩
  | y => exact ⟨0, 0, 0, by intro h; simp only [value, dx, dy]; ring⟩
  | xy => exact ⟨u * v, 0, 0, by intro h; simp only [value, dx, dy]; ring⟩
  | cubeY =>
    exact ⟨3 * x ^ 2 * u * v, 3 * x * u ^ 2 * v, u ^ 3 * v,
      by intro h; simp only [value, dx, dy]; ring⟩

/-- Polynomial continuation of the normal divided difference. -/
def divided : AxisTest → ℝ → ℝ → ℝ
  | .sq, _, _ => 0
  | .y, _, _ => 0
  | .xy, _, _ => 1
  | .cubeY, x, t => x ^ 2 + x * t + t ^ 2

theorem divided_eq (φ : AxisTest) (x t : ℝ) (hne : x ≠ t) :
    (φ.dy x - φ.dy t) / (x - t) = φ.divided x t := by
  apply (div_eq_iff (sub_ne_zero.mpr hne)).2
  cases φ <;> simp only [dy, divided] <;> ring

end AxisTest

/-- Rotation coefficient J(x,0) dotted with the gradient. -/
def axisSpin (φ : AxisTest) : ℝ → ℝ := fun x => - (0 : ℝ) * φ.dx x + x * φ.dy x

/-- Symmetrized kernel on the axis, with κ standing for 1/(4π).
Real division by zero gives the prescribed zero on the diagonal. -/
def axisKernel (κ : ℝ) (φ : AxisTest) (x t : ℝ) : ℝ :=
  κ * ((-(0 - 0) * (φ.dx x - φ.dx t) + (x - t) * (φ.dy x - φ.dy t)) /
    ((x - t) ^ 2 + (0 - 0) ^ 2))

theorem axisKernel_diag (κ : ℝ) (φ : AxisTest) (x : ℝ) :
    axisKernel κ φ x x = 0 := by
  simp [axisKernel]

theorem axisKernel_eq (κ : ℝ) (φ : AxisTest) (x t : ℝ) (hne : x ≠ t) :
    axisKernel κ φ x t = κ * φ.divided x t := by
  unfold axisKernel
  rw [← φ.divided_eq x t hne]
  congr 1
  simp only [sub_self, neg_zero, zero_mul, zero_add, zero_pow (by decide : 2 ≠ 0), add_zero]
  have h : x - t ≠ 0 := sub_ne_zero.mpr hne
  apply (div_eq_div_iff (pow_ne_zero 2 h) h).2
  ring

namespace AxisIntegral

variable (L : AxisIntegral)

theorem eval_const (c : ℝ) : L.eval (fun _ => c) = c * L.moment 0 := by
  simpa [moment] using L.eval_mul c (L.const_mem 1)

theorem eval_id : L.eval (fun x => x) = L.moment 1 := by simp [moment]

theorem eval_zero : L.eval (fun _ => 0) = 0 := by rw [L.eval_const, zero_mul]

/-- The diagonal can be changed before the inner integration. -/
theorem eval_kernel (κ : ℝ) (φ : AxisTest) (x : ℝ) :
    L.eval (axisKernel κ φ x) = L.eval (fun t => κ * φ.divided x t) := by
  apply L.eval_congr x
  exact fun t h => axisKernel_eq κ φ x t (Ne.symm h)

/-- Factor the quadratic terms of the cubic test by linearity. -/
theorem eval_cubeY (κ x : ℝ) :
    L.eval (axisKernel κ .cubeY x) =
      κ * (x ^ 2 * L.moment 0 + x * L.moment 1 + L.moment 2) := by
  have h₁ := L.const_mem (x ^ 2)
  have h₂ := L.mul_mem x L.id_mem
  have h₃ := L.add_mem h₁ h₂
  rw [L.eval_kernel]
  simp only [AxisTest.divided]
  rw [L.eval_mul κ (L.add_mem h₃ L.sq_mem),
    L.eval_add h₃ L.sq_mem, L.eval_add h₁ h₂, L.eval_const, L.eval_mul x L.id_mem, L.eval_id]
  rfl

/-- The cubic interaction before specializing the mass. -/
theorem eval_eval_cubeY_general (κ : ℝ) :
    L.eval (fun x => L.eval (axisKernel κ .cubeY x)) =
      κ * (2 * L.moment 0 * L.moment 2 + L.moment 1 ^ 2) := by
  have hq := L.mul_mem (L.moment 0) L.sq_mem
  have hs := L.mul_mem (L.moment 1) L.id_mem
  have hc := L.const_mem (L.moment 2)
  have ha := L.add_mem hq hs
  have inner (x : ℝ) : L.eval (axisKernel κ .cubeY x) =
      κ * (L.moment 0 * x ^ 2 + L.moment 1 * x + L.moment 2) := by
    rw [L.eval_cubeY]
    ring
  simp only [inner]
  rw [L.eval_mul κ (L.add_mem ha hc), L.eval_add ha hc, L.eval_add hq hs,
    L.eval_mul _ L.sq_mem, L.eval_mul _ L.id_mem, L.eval_id, L.eval_const]
  unfold moment
  ring

theorem eval_eval_cubeY (κ : ℝ) (h₀ : L.moment 0 = 0) :
    L.eval (fun x => L.eval (axisKernel κ .cubeY x)) = κ * L.moment 1 ^ 2 := by
  simp [L.eval_eval_cubeY_general, h₀]

end AxisIntegral

/-- Translation, rotation, and symmetrized interaction in the weak identity. -/
def axisRows (L : AxisIntegral) (κ : ℝ) (φ : AxisTest) : ℝ × ℝ × ℝ × ℝ :=
  (L.eval φ.dx, L.eval φ.dy, L.eval (fun x => axisSpin φ x),
   L.eval (fun x => L.eval (axisKernel κ φ x)))

theorem axisRows_sq (L : AxisIntegral) (κ : ℝ) (_h₀ : L.moment 0 = 0) :
    axisRows L κ .sq = (L.moment 1, 0, 0, 0) := by
  simp [axisRows, axisSpin, L.eval_kernel, AxisTest.dx, AxisTest.dy,
    AxisTest.divided, L.eval_id, L.eval_zero]

theorem axisRows_y (L : AxisIntegral) (κ : ℝ) (h₀ : L.moment 0 = 0) :
    axisRows L κ .y = (0, 0, L.moment 1, 0) := by
  simp [axisRows, axisSpin, L.eval_kernel, AxisTest.dx, AxisTest.dy,
    AxisTest.divided, L.eval_id, L.eval_const, h₀]

theorem axisRows_xy (L : AxisIntegral) (κ : ℝ) (h₀ : L.moment 0 = 0) :
    axisRows L κ .xy = (0, L.moment 1, L.moment 2, 0) := by
  simp [axisRows, axisSpin, L.eval_kernel, AxisTest.dx, AxisTest.dy,
    AxisTest.divided, L.eval_id, L.eval_const, h₀, ← sq]
  rfl

theorem axisRows_cubeY (L : AxisIntegral) (κ : ℝ) (h₀ : L.moment 0 = 0) :
    axisRows L κ .cubeY = (0, L.moment 3, L.moment 4, κ * L.moment 1 ^ 2) := by
  have hs : axisSpin .cubeY = fun x => x ^ 4 := by
    funext x
    simp only [axisSpin, AxisTest.dy, AxisTest.dx]
    ring
  rw [axisRows, hs, L.eval_eval_cubeY κ h₀]
  simp [AxisTest.dx, AxisTest.dy, L.eval_zero, AxisIntegral.moment]

end VortexSheets
