import VortexSheets.Exclusion

/-!
# Finite signed patch systems

Allow the number of components and all signed strengths to vary. This
includes cancelling patches and has no connectedness hypothesis.
-/
noncomputable section
namespace VortexSheets
open MeasureTheory Set

variable {ι : Type*}

/-- A finite sum of constant-strength patches. -/
def patches (I : Finset ι) (s : ι → Set Plane) (γ : ι → ℝ) (p : Plane) :=
  ∑ i ∈ I, (s i).indicator (fun _ => γ i) p

theorem Equilibrium.of_patches {I : Finset ι} {s : ι → Set Plane} {γ : ι → ℝ} {a b Ω : ℝ}
    (hm : ∀ i ∈ I, MeasurableSet (s i)) (hb : ∀ i ∈ I, Bornology.IsBounded (s i))
    (he : Stationary (patches I s γ) (fun p => (a,b) + Ω • turn p)) :
    Equilibrium (patches I s γ) a b Ω := by
  refine ⟨I.measurable_fun_sum (fun i hi => measurable_const.indicator (hm i hi)), ?_, ?_, he⟩
  · refine ⟨∑ i ∈ I, |γ i|, fun p => (Finset.abs_sum_le_sum_abs _ _).trans ?_⟩
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : p ∈ s i <;> simp [h]
  · have h := I.finite_toSet.isCompact_biUnion (f := fun i => closure (s i))
      (fun i hi => (hb i hi).isCompact_closure)
    apply HasCompactSupport.intro h
    intro p hp
    exact Finset.sum_eq_zero fun i hi => indicator_of_notMem
      (fun hpi => hp (mem_iUnion₂.mpr ⟨i,hi,subset_closure hpi⟩)) _

theorem no_prandtl_munk_signed_patches {α : ℝ} (hα : α ≠ 0)
    (I : ℕ → Finset ι) (s : ℕ → ι → Set Plane) (γ : ℕ → ι → ℝ) {a b Ω : ℕ → ℝ}
    (hm : ∀ n, ∀ i ∈ I n, MeasurableSet (s n i))
    (hb : ∀ n, ∀ i ∈ I n, Bornology.IsBounded (s n i))
    (he : ∀ n, Stationary (patches (I n) (s n) (γ n)) (fun p => (a n,b n) + Ω n • turn p)) :
    ¬ WeakLimit (fun n => patches (I n) (s n) (γ n)) (pmCharge α).eval :=
  no_prandtl_munk_limit hα (fun n => Equilibrium.of_patches (hm n) (hb n) (he n))

end VortexSheets
