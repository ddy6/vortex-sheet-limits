import VortexSheets.TransportBase

/-!
# Constant-strength elliptical patches

The major axis is horizontal and its midpoint is `(c, 0)`. The strength
is normalized so that collapsing the vertical axis preserves circulation.
-/

noncomputable section
namespace VortexSheets
open Set MeasureTheory

def ellipseSet (c R e : ℝ) : Set Plane :=
  {p | (p.1 - c) ^ 2 / R ^ 2 + p.2 ^ 2 / e ^ 2 < 1}

def ellipseDensity (c R e Ω : ℝ) : Plane → ℝ :=
  (ellipseSet c R e).indicator (fun _ => Ω * R / e)

theorem isOpen_ellipseSet (c R e : ℝ) : IsOpen (ellipseSet c R e) :=
  isOpen_lt ((((continuous_fst.sub continuous_const).pow 2).div_const _).add
    ((continuous_snd.pow 2).div_const _)) continuous_const

theorem measurableSet_ellipseSet (c R e : ℝ) : MeasurableSet (ellipseSet c R e) :=
  (isOpen_ellipseSet c R e).measurableSet

variable {c R e Ω : ℝ} {p : Plane}

theorem ellipseDensity_of_mem (hp : p ∈ ellipseSet c R e) :
    ellipseDensity c R e Ω p = Ω * R / e := indicator_of_mem hp _

theorem ellipseDensity_of_notMem (hp : p ∉ ellipseSet c R e) :
    ellipseDensity c R e Ω p = 0 := indicator_of_notMem hp _

theorem ellipse_bounds (hR : 0 < R) (he : 0 < e) (hp : p ∈ ellipseSet c R e) :
    |p.1 - c| < R ∧ |p.2| < e := by
  change (p.1 - c) ^ 2 / R ^ 2 + p.2 ^ 2 / e ^ 2 < 1 at hp
  have h₁ : (p.1 - c) ^ 2 / R ^ 2 < 1 :=
    lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hp
  have h₂ : p.2 ^ 2 / e ^ 2 < 1 :=
    lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) hp
  rw [div_lt_iff₀ (by positivity), one_mul, sq_lt_sq, abs_of_pos hR] at h₁
  rw [div_lt_iff₀ (by positivity), one_mul, sq_lt_sq, abs_of_pos he] at h₂
  exact ⟨h₁, h₂⟩

theorem isBounded_ellipseSet (c : ℝ) (hR : 0 < R) (he : 0 < e) :
    Bornology.IsBounded (ellipseSet c R e) := by
  refine (isCompact_Icc (a := (c - R, -e)) (b := (c + R, e))).isBounded.subset ?_
  intro p hp
  obtain ⟨hx, hy⟩ := ellipse_bounds hR he hp
  obtain ⟨hxl, hxu⟩ := abs_lt.mp hx
  obtain ⟨hyl, hyu⟩ := abs_lt.mp hy
  exact ⟨⟨by change c - R ≤ p.1; linarith, hyl.le⟩,
    ⟨by change p.1 ≤ c + R; linarith, hyu.le⟩⟩

theorem measurable_ellipseDensity (c R e Ω : ℝ) : Measurable (ellipseDensity c R e Ω) :=
  measurable_const.indicator (measurableSet_ellipseSet c R e)

theorem abs_ellipseDensity_le (c R e Ω : ℝ) (p : Plane) :
    |ellipseDensity c R e Ω p| ≤ |Ω * R / e| := by
  by_cases hp : p ∈ ellipseSet c R e
  · exact (congrArg abs (ellipseDensity_of_mem hp)).le
  · rw [ellipseDensity_of_notMem hp, abs_zero]
    exact abs_nonneg _

theorem hasCompactSupport_ellipseDensity (c Ω : ℝ) (hR : 0 < R) (he : 0 < e) :
    HasCompactSupport (ellipseDensity c R e Ω) :=
  HasCompactSupport.intro (isBounded_ellipseSet c hR he).isCompact_closure fun _ hp =>
    ellipseDensity_of_notMem (fun h => hp (subset_closure h))

theorem integrable_ellipseDensity (c Ω : ℝ) (hR : 0 < R) (he : 0 < e) :
    Integrable (ellipseDensity c R e Ω) :=
  (integrableOn_const (C := Ω * R / e)
    (isBounded_ellipseSet c hR he).measure_lt_top.ne).integrable_indicator
      (measurableSet_ellipseSet c R e)

end VortexSheets
