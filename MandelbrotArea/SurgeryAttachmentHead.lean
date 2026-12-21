module

public import MandelbrotArea.SurgeryAttachmentDensity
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Uniform control of every finite list of low periods
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase.Attachment

open RadialSum RadialSum.TracePair.Chebyshev

variable {c t x y z w : ℂ} {n i j k m p q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ}


public lemma continuous_gap (s : Repelling c) (D : ↑components) (h : ‖t‖ ≤ 1) :
    ContinuousAt (gap c D) t := by
  exact ((continuousAt_const.sub (NeutralCycle.at_circle D h).continuousAt).norm.log
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (separate s D h)))).sub continuousAt_const

public lemma head_bound (s : Repelling c) (m : ℕ) :
    ∃ A : ℝ, ∀ t : ℂ, ‖t‖ ≤ 1 → (∑ p ∈ Finset.range m, row c t p) ≤ A := by
  let g := fun t ↦ ∑ p ∈ Finset.range m, row c t p
  have d : ContinuousOn g (closedBall 0 1) := by
    unfold g row
    refine continuousOn_finsetSum _ fun p _ ↦ continuousOn_finsetSum _ fun D _ ↦ ?_
    intro t a
    refine ContinuousAt.continuousWithinAt ?_
    have l : ‖t^p‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp a)
    exact (continuous_gap s D l).comp (f:=fun u : ℂ ↦ u^p) (continuousAt_id.pow p)
  obtain ⟨z,_,h⟩ := (isCompact_closedBall (0:ℂ) 1).exists_isMaxOn
    ⟨0,mem_closedBall_self zero_le_one⟩ d
  exact ⟨g z,fun t h' ↦ h (mem_closedBall_zero_iff.mpr h')⟩
end Phase.Attachment

end
end MandelbrotArea.Periods.Susceptibility
