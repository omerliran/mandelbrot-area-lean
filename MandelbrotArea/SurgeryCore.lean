module

public import MandelbrotArea.SurgeryTubeWalls
public import MandelbrotArea.ExceptionalReduction
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A geometric obstruction on the remaining infinitely renormalizable frontier
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Terminal

variable {K T W D : Set ℂ} {q : ℕ} {η : ℝ}


@[expose] public def wallCore (A : ℝ) :=
  {c : ℂ | c ∈ frontier MandelbrotArea.M ∧ c ∈ coreExceptional ∧
    InfiniteReturns c ∧ tubeWalls c A}

public theorem frontier_core :
    ∃ A : ℝ, 1 ≤ A ∧ (frontier MandelbrotArea.M ∩ {c | InfiniteReturns c}) =ᵐ[volume]
      wallCore A := by
  obtain ⟨A,p,h⟩ := tubes
  refine ⟨A,p,eventuallyEqSet_iff.mpr ?_⟩
  filter_upwards [eventuallyEqSet_iff.mp exceptional_ae_core,
    (ae_restrict_iff' isOpen_interior.measurableSet.compl).mp
      (thick_ae (interior exceptional)ᶜ)] with c g d
  refine ⟨fun a ↦ ?_,fun b ↦ ⟨b.1,b.2.2.1⟩⟩
  have k := g.mp (frontier_subset a.1)
  have t : c ∉ interior exceptional := fun e ↦ a.1.2
    (interior_mono (show exceptional ⊆ MandelbrotArea.M from sdiff_subset) e)
  exact ⟨a.1,k,a.2,h a.2 k.2.2.2.2.2.2 (d t)⟩

/-- Only the frontier branch is reduced to the wall obstruction.
Possible exceptional interior still requires a separate argument. -/
public theorem wall_split :
    ∃ A : ℝ, 1 ≤ A ∧ (volume exceptional = 0 ↔
      volume (coreExceptional ∩ {c | ¬InfiniteReturns c}) = 0 ∧
      volume (interior exceptional ∩ {c | InfiniteReturns c}) = 0 ∧
      volume (wallCore A) = 0) := by
  obtain ⟨A,p,h⟩ := frontier_core
  refine ⟨A,p,?_⟩
  rw [← measure_congr h]
  constructor
  · intro f
    exact ⟨(exceptional_null_split.mp f).2,measure_mono_null
      (inter_subset_left.trans interior_subset) f,
      measure_mono_null (inter_subset_left.trans frontier_subset) f⟩
  rintro ⟨k,y,w⟩
  refine exceptional_null_split.mpr ⟨measure_mono_null ?_ (measure_union_null y w),k⟩
  intro x t
  have e := t.1.1
  rw [ReturnRatio.exact_split] at e
  exact e.elim (fun g ↦ Or.inr ⟨g,t.2⟩) (fun g ↦ Or.inl ⟨g,t.2⟩)

end Terminal

end
end MandelbrotArea.Periods.Surgery
