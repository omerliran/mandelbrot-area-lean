module

public import MandelbrotArea.DiskCoverBasic
import Mathlib.Topology.Order.IsLUB

/-!
# A minimizing sequence of trial maps

The norm of the derivative at the center has a finite infimum.
Any limit of the derivatives along the chosen ultrafilter realizes it.
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {U : Set ℂ}

public theorem trial_sequence (s : U ⊆ disk) :
    ∃ (F : ℕ → ℂ → ℂ) (L : Ultrafilter ℕ), (∀ n, Trial U (F n)) ∧
      ∀ ⦃P : ℂ → ℂ⦄, Tendsto (fun n => deriv (F n) 0) (L : Filter ℕ) (𝓝 (deriv P 0)) →
        ∀ ⦃Q : ℂ → ℂ⦄, Trial U Q → ‖deriv P 0‖ ≤ ‖deriv Q 0‖ := by
  have first : Trial U id := by
    refine ⟨analyticOnNhd_id,fun _ h ↦ h,rfl,?_⟩
    intro V _ _ sub x _ _
    exact ⟨id,⟨analyticOnNhd_id,fun _ h ↦ s (sub h),fun _ _ ↦ rfl⟩,rfl⟩
  let D : Set ℝ := {r | ∃ P, Trial U P ∧ ‖deriv P 0‖ = r}
  have d : D.Nonempty := ⟨_,id,first,rfl⟩
  have b : BddBelow D := by
    refine ⟨0,?_⟩
    rintro _ ⟨P,_,rfl⟩
    exact norm_nonneg _
  obtain ⟨u,_,t,m⟩ := exists_seq_tendsto_sInf d b
  have pick : ∀ n, ∃ P, Trial U P ∧ ‖deriv P 0‖ = u n := m
  choose F h e using pick
  let L := Ultrafilter.of (atTop : Filter ℕ)
  refine ⟨F,L,h,?_⟩
  intro P p Q q
  have v : Tendsto u (L : Filter ℕ) (𝓝 ‖deriv P 0‖) :=
    p.norm.congr e
  rw [tendsto_nhds_unique v (t.mono_left (Ultrafilter.of_le _))]
  exact csInf_le b ⟨Q,q,rfl⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
