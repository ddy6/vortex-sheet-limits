import VortexSheets.EllipseSlope

/-!
# Signed length of a chord through an interior point

After the Jacobian cancels the inverse-distance singularity, opposite halves
of a chord contribute with opposite signs. The resulting signed length is
the sum of the roots of the quadratic cutting out the chord.
-/

noncomputable section
namespace VortexSheets
open MeasureTheory Set

private theorem quadratic_chord (A B C : ℝ) (hA : 0 < A) (hC : C < 0) :
    ∃ l u : ℝ, l < 0 ∧ 0 < u ∧ l + u = -2 * B / A ∧
      ∀ s : ℝ, A * s ^ 2 + 2 * B * s + C < 0 ↔ s ∈ Ioo l u := by
  let d := B ^ 2 - A * C
  have hB : B ^ 2 < d := lt_sub_iff_add_lt.mpr
    (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hA hC))
  have hl : -B < Real.sqrt d := Real.lt_sqrt_of_sq_lt (by rwa [neg_sq])
  have hu : B < Real.sqrt d := Real.lt_sqrt_of_sq_lt hB
  refine ⟨(-Real.sqrt d - B) / A, (Real.sqrt d - B) / A,
    div_neg_of_neg_of_pos (by linarith) hA, div_pos (sub_pos.mpr hu) hA, by ring, ?_⟩
  intro s
  have hi : (A * s + B) ^ 2 = A * (A * s ^ 2 + 2 * B * s + C) + d := by
    unfold d
    ring
  calc
    _ ↔ (A * s + B) ^ 2 < d := by
      rw [hi, add_lt_iff_neg_right, mul_neg_iff]
      simp [hA, hA.not_gt]
    _ ↔ |A * s + B| < Real.sqrt d := by
      rw [Real.lt_sqrt (abs_nonneg _), sq_abs]
    _ ↔ _ := by
      rw [abs_lt, mem_Ioo, div_lt_iff₀ hA, lt_div_iff₀ hA, mul_comm A s]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

variable {c R e : ℝ} {p : Plane}

private theorem ellipse_ineq (hR : 0 < R) (he : 0 < e) :
    p ∈ ellipseSet c R e ↔
      e ^ 2 * (p.1 - c) ^ 2 + R ^ 2 * p.2 ^ 2 - R ^ 2 * e ^ 2 < 0 := by
  change (p.1 - c) ^ 2 / R ^ 2 + p.2 ^ 2 / e ^ 2 < 1 ↔ _
  rw [div_add_div _ _ (pow_ne_zero 2 hR.ne') (pow_ne_zero 2 he.ne'),
    div_lt_iff₀ (by positivity), one_mul, sub_lt_zero, mul_comm ((p.1 - c) ^ 2)]

theorem ellipse_chord (hR : 0 < R) (he : 0 < e) (hp : p ∈ ellipseSet c R e) (t : ℝ) :
    ∃ l u : ℝ, l < 0 ∧ 0 < u ∧
      l + u = -2 * (e ^ 2 * (p.1 - c) + R ^ 2 * p.2 * t) / (e ^ 2 + R ^ 2 * t ^ 2) ∧
      ∀ s : ℝ, p + (s, s * t) ∈ ellipseSet c R e ↔ s ∈ Ioo l u := by
  obtain ⟨l, u, hl, hu, hs, h⟩ := quadratic_chord (e ^ 2 + R ^ 2 * t ^ 2)
    (e ^ 2 * (p.1 - c) + R ^ 2 * p.2 * t) _ (by positivity) ((ellipse_ineq hR he).mp hp)
  refine ⟨l, u, hl, hu, hs, fun s => ?_⟩
  rw [ellipse_ineq hR he, ← h s]
  simp only [Prod.fst_add, Prod.snd_add]
  ring_nf

private theorem signed_chord_integral {l u : ℝ} (hl : l < 0) (hu : 0 < u)
    (G : ℝ → Plane) (v : Plane)
    (hin : ∀ s ∈ Ioo l u, s ≠ 0 → s • G s = v)
    (hout : ∀ s ∉ Ioo l u, G s = 0) :
    (∫ s, |s| • G s) = (l + u) • v := by
  have hpos : Integrable ((Ioo 0 u).indicator (fun _ => v)) :=
    (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      measurableSet_Ioo
  have hneg : Integrable ((Ioo l 0).indicator (fun _ => v)) :=
    (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      measurableSet_Ioo
  have heq (s : ℝ) : |s| • G s =
      (Ioo 0 u).indicator (fun _ => v) s - (Ioo l 0).indicator (fun _ => v) s := by
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · rw [indicator_of_notMem (show s ∉ Ioo 0 u from fun h => hs.not_ge h.1.le),
        abs_of_neg hs, neg_smul, zero_sub]
      by_cases hls : l < s
      · rw [indicator_of_mem (show s ∈ Ioo l 0 from ⟨hls, hs⟩), hin s ⟨hls, hs.trans hu⟩ hs.ne]
      · rw [indicator_of_notMem (fun h => hls h.1), hout s (fun h => hls h.1), smul_zero]
    · simp
    · rw [indicator_of_notMem (show s ∉ Ioo l 0 from fun h => hs.not_ge h.2.le),
        abs_of_pos hs, sub_zero]
      by_cases hsu : s < u
      · rw [indicator_of_mem (show s ∈ Ioo 0 u from ⟨hs, hsu⟩), hin s ⟨hl.trans hs, hsu⟩ hs.ne']
      · rw [indicator_of_notMem (fun h => hsu h.2), hout s (fun h => hsu h.2), smul_zero]
  simp_rw [heq]
  rw [integral_sub hpos hneg, integral_indicator_const _ measurableSet_Ioo,
    integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Ioo, Real.volume_real_Ioo,
    sub_zero, zero_sub, max_eq_left hu.le, max_eq_left (neg_nonneg.mpr hl.le), ← sub_smul,
    sub_neg_eq_add, add_comm]

/-- The slope integrand after integrating along one chord. -/
def chordVelocity (R e x y t : ℝ) : Plane :=
  (-2 * (e ^ 2 * x + R ^ 2 * y * t) / (e ^ 2 + R ^ 2 * t ^ 2)) •
    ((2 * κ / (1 + t ^ 2)) • (t, -1))

theorem integral_ellipse_chord (hR : 0 < R) (he : 0 < e) (hp : p ∈ ellipseSet c R e) (t : ℝ) :
    (∫ s : ℝ, |s| • ellipseKernel c R e p (s, s * t)) =
      chordVelocity R e (p.1 - c) p.2 t := by
  obtain ⟨l, u, hl, hu, hsum, hline⟩ := ellipse_chord hR he hp t
  rw [chordVelocity, ← hsum]
  refine signed_chord_integral hl hu (fun s => ellipseKernel c R e p (s, s * t)) _ ?_ ?_
  · intro s hs hs₀
    have hmem : (s, s * t) ∈ {z | p + z ∈ ellipseSet c R e} := (hline s).mpr hs
    change s • ellipseKernel c R e p (s, s * t) = _
    rw [ellipseKernel, indicator_of_mem hmem]
    have hfactor : s ^ 2 + (s * t) ^ 2 = s ^ 2 * (1 + t ^ 2) := by ring
    rw [biotSavartKernel, radSq_neg, turn_neg]
    ext <;> simp only [radSq, turn, hfactor, Prod.smul_fst, Prod.smul_snd, Prod.fst_neg,
      Prod.snd_neg, smul_eq_mul] <;> field_simp
  · intro s hs
    exact indicator_of_notMem (s := {z | p + z ∈ ellipseSet c R e})
      (a := (s, s * t)) (fun h => hs ((hline s).mp h)) _

end VortexSheets
