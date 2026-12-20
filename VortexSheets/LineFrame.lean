import VortexSheets.Detection
import VortexSheets.Traces
import VortexSheets.Recovery

/-!
# A frame determined by a nonzero atomless straight limit

Two normal tests detect an affine function and one tangential test detects
horizontal translation. All tests here are compact, even when the measure has
no moment of positive order.
-/

noncomputable section
namespace VortexSheets.LineData
open MeasureTheory Filter Topology
open scoped ContDiff

variable {X : Type} [MeasurableSpace X] {l : LineData X}
  {w : ℕ → Plane → ℝ} {a b Ω : ℕ → ℝ}

theorem eval_mul_sub (l : LineData X) {k : ℝ → ℝ} (hk : Continuous k)
    (hc : HasCompactSupport k) (d : ℝ) :
    l.eval (fun x => (x-d) * k x) = l.eval (fun x => x * k x) - d * l.eval k := by
  have hi := l.integrable_compact (continuous_id.mul hk) (hc.mul_left (f := id))
  simp only [id_eq] at hi
  simp only [eval]
  rw [← integral_const_mul, ← integral_sub hi ((l.integrable_compact hk hc).const_mul d)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by ring

set_option maxHeartbeats 800000 in
theorem Nonzero.full_rank (hl : l.Nonzero) :
    ∃ φ : Fin 3 → Plane → ℝ, (∀ i, ContDiff ℝ ∞ (φ i)) ∧
      (∀ i, HasCompactSupport (φ i)) ∧ minor (fun i => testRow l.charge.eval (φ i)) ≠ 0 := by
  obtain ⟨f,hf,cf,hf₀⟩ := hl.exists_deriv
  obtain ⟨g,hg,cg,hg₀⟩ := hl.exists_smooth
  let d := l.eval (fun x => x * g x) / l.eval g
  obtain ⟨k,hk,ck,hk₀⟩ := hl.exists_mul_sub d
  have hdet : l.eval g * l.eval (fun x => x * k x) -
      l.eval k * l.eval (fun x => x * g x) ≠ 0 := by
    rw [l.eval_mul_sub hk.continuous ck] at hk₀
    have he : l.eval g * (l.eval (fun x => x * k x) - d * l.eval k) =
        l.eval g * l.eval (fun x => x * k x) - l.eval k * l.eval (fun x => x * g x) := by
      unfold d
      field_simp
    rw [← he]
    exact mul_ne_zero hg₀ hk₀
  refine ⟨![liftTest f (fun _ => 0), liftTest (fun _ => 0) g, liftTest (fun _ => 0) k],
    ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> dsimp
    · exact liftTest_smooth hf contDiff_const
    · exact liftTest_smooth (contDiff_const (c := (0:ℝ))) hg
    · exact liftTest_smooth (contDiff_const (c := (0:ℝ))) hk
  · intro i
    fin_cases i <;> dsimp
    · exact liftTest_compact cf HasCompactSupport.zero
    · exact liftTest_compact HasCompactSupport.zero cg
    · exact liftTest_compact HasCompactSupport.zero ck
  · change frameMinor (testRow l.charge.eval (liftTest f (fun _ => 0)))
      (testRow l.charge.eval (liftTest (fun _ => 0) g))
      (testRow l.charge.eval (liftTest (fun _ => 0) k)) ≠ 0
    rw [l.tangent_row hf, l.normal_row hg, l.normal_row hk]
    simpa [frameMinor] using mul_ne_zero hf₀ hdet

/-- The given generators converge, and their limit satisfies all the
normal equations simultaneously. -/
theorem Nonzero.limit_frame (hl : l.Nonzero) (hw : WeakLimit w l.charge.eval)
    (he : ∀ n, Equilibrium (w n) (a n) (b n) (Ω n)) :
    ∃ b₀ Ω₀ : ℝ, Tendsto (fun n => (a n,b n,Ω n)) atTop (𝓝 (0,b₀,Ω₀)) ∧ l.Identity b₀ Ω₀ := by
  obtain ⟨φ, hφ, hc, hm⟩ := hl.full_rank
  let v := recover (fun i => testRow l.charge.eval (φ i))
  have hv : Tendsto (fun n => (a n,b n,Ω n)) atTop (𝓝 v) := hw.tendsto_generator he hφ hc hm
  obtain ⟨f, hf, cf, hf₀⟩ := hl.exists_deriv
  have ht := hw.solvesRow_of_tendsto he hv
    (liftTest_smooth hf (contDiff_const (c := (0 : ℝ)))) (liftTest_compact cf HasCompactSupport.zero)
  rw [l.tangent_row hf] at ht
  have hzero : v.1 = 0 := by
    have hmul : v.1 * l.eval (deriv f) = 0 := by simpa [SolvesRow] using ht.symm
    exact (mul_eq_zero.mp hmul).resolve_right hf₀
  refine ⟨v.2.1, v.2.2, ?_, ?_⟩
  · rw [← hzero]
    exact hv
  · intro g hg cg
    have hn := hw.solvesRow_of_tendsto he hv (liftTest_smooth (contDiff_const (c := (0:ℝ))) hg)
      (liftTest_compact HasCompactSupport.zero cg)
    rw [l.normal_row hg] at hn
    simpa [SolvesRow] using hn

end VortexSheets.LineData
