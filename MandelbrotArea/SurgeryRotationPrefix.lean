module

public import MandelbrotArea.SurgeryRotationCoefficients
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
# Using whole prefixes without any convergence at the boundary
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase

variable {c t x y z w : ℂ} {n i j k m q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ}


@[expose] public def twisted (c t : ℂ) (N : ℕ) := ∑ i ∈ Finset.range N, weightedTerm c t i

public theorem cut (s : InfiniteReturns c) (v : Level c q U V)
    (b : ‖t‖ = 1) (h : t^q = 1) (N : ℕ) :
    twisted c t N =
      ∑ i ∈ Finset.range N, multiplier c t i * partialSum c (N-i) := by
  induction N with
  | zero => simp [twisted]
  | succ N ih =>
    rw [show twisted c t (N+1) = twisted c t N + weightedTerm c t N from
      Finset.sum_range_succ _ _,ih,coefficients s v b h]
    conv_rhs => rw [Finset.sum_range_succ]
    rw [Finset.sum_range_succ,← add_assoc,← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i l ↦ ?_
      rw [Nat.succ_sub (Nat.le_of_lt (Finset.mem_range.mp l)),partialSum_step,mul_add]
    simp [partialSum]

public theorem padded (s : InfiniteReturns c) (v : Level c q U V)
    (b : ‖t‖ = 1) (h : t^q = 1) (N : ℕ) :
    HasSum (fun i ↦ multiplier c t i * partialSum c (N-i)) (twisted c t N) := by
  rw [cut s v b h]
  refine hasSum_sum_of_ne_finset_zero ?_
  intro i u
  rw [Nat.sub_eq_zero_of_le (le_of_not_gt fun y ↦ u (Finset.mem_range.mpr y))]
  simp [partialSum]
end Phase

end
end MandelbrotArea.Periods.Susceptibility
