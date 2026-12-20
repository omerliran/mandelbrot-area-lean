module

public import MandelbrotArea.TileGrowthBranch
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Binary choices of nested tiles
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
noncomputable section

open Expansion Tip Julia Visits

variable {c x y z w : ℂ} {n i j k m q N : ℕ} {U V S : Set ℂ}
  {r R b B t T L ε δ η : ℝ}

namespace BranchTile

/-- The union of two different choices may contain contacts.
Every point in both is periodic. -/
public theorem fork (s : InfiniteReturns c) (a : BranchTile c t) :
    ∃ B : Bool → BranchTile c t, (∀ e, a.period < (B e).period ∧ (B e).region ⊆ a.region) ∧
      ∀ {e f}, e ≠ f → ∀ x ∈ (B e).region ∩ (B f).region,
        point c x (B e).period = x := by
  obtain ⟨q,U,V,h,u,v,j,k,y,⟨J,Y,H⟩,⟨K,Z,G⟩⟩ :=
    a.many.refine s (Or.inr ⟨_,_,a.level⟩)
  let l : BranchTile c t := ⟨q,U,V,h,j,Y,H⟩
  let r : BranchTile c t := ⟨q,U,V,h,k,Z,G⟩
  refine ⟨fun e ↦ if e then r else l,?_,?_⟩
  · intro e
    cases e
    · have L := subset_parent a.level h v j.val
      rw [J] at L
      exact ⟨u,L⟩
    · have R := subset_parent a.level h v k.val
      rw [K] at R
      exact ⟨u,R⟩
  intro e f d x X
  cases e <;> cases f
  · exact (d rfl).elim
  · exact contact_after h j k y X.1 X.2
  · exact contact_after h k j y.symm X.1 X.2
  exact (d rfl).elim

@[expose] public def next (s : InfiniteReturns c) (a : BranchTile c t) :=
  (fork s a).choose

@[expose] public def chain (s : InfiniteReturns c) (a : BranchTile c t) (ω : ℕ → Bool) :
    ℕ → BranchTile c t
  | 0 => a
  | n+1 => next s (chain s a ω n) (ω n)

@[expose] public def limitSet (s : InfiniteReturns c) (a : BranchTile c t) (ω : ℕ → Bool) :=
  ⋂ n : ℕ, (chain s a ω n).region

public lemma step (s : InfiniteReturns c) (a : BranchTile c t) (ω : ℕ → Bool) (n : ℕ) :
    (chain s a ω n).period < (chain s a ω (n+1)).period ∧
    (chain s a ω (n+1)).region ⊆ (chain s a ω n).region :=
  (fork s _).choose_spec.1 (ω n)

end BranchTile

end
end MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
