module

public import MandelbrotArea.SurgeryRotationPrefix
public import MandelbrotArea.SurgeryRotationRemoved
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
# A boundary transformation law for untapered partial sums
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


@[expose] public def response (c t : ℂ) := Complex.exp (∑' i, change c t i)

public lemma response_eq (s : InfiniteReturns c) (v : Level c q U V)
    (b : ‖t‖ = 1) (h : t^q = 1) :
    ∑' i, multiplier c t i = response c t := by
  simpa only [analyticSum,multiplier,response,one_pow,one_mul] using
    expRow_value (change_sum s v b h) (show ‖(1:ℂ)‖ ≤ 1 by simp)

public lemma loss (s : InfiniteReturns c) (v : Level c q U V)
    (b : ‖t‖ = 1) (h : t^q = 1) (n : ℕ) :
    ∑' i, multiplier c t i * removed c n i =
      (twisted c t (n+1) - response c t * partialSum c (n+1)) / (Renorm.weights c n : ℂ) := by
  have G := ((padded s v b h (n+1)).sub (((response_eq s v b h) ▸
    (multiplier_sum s v b h).hasSum : HasSum (multiplier c t) (response c t)).mul_right
    (partialSum c (n+1)))).div_const (Renorm.weights c n : ℂ)
  apply HasSum.tsum_eq
  exact G.congr_fun fun i ↦ by rw [removed,← mul_sub,← mul_div_assoc]

/-- At any fixed root of unity of a level period, the unweighted
partial sums transform by a nonzero multiplier to leading order in
absolute reciprocal mass. No radial convergence is assumed. -/
public theorem rotation (s : InfiniteReturns c) (v : Level c q U V)
    (b : ‖t‖ = 1) (h : t^q = 1) :
    Tendsto (fun n ↦ (twisted c t (n+1) - response c t * partialSum c (n+1)) /
      (Renorm.weights c n : ℂ)) atTop (𝓝 0) := by
  simp_rw [← loss s v b h]
  have F (i : ℕ) : Tendsto (fun n ↦ multiplier c t i * removed c n i) atTop (𝓝 0) := by
    simpa only [mul_zero] using (removed_zero s i).const_mul (multiplier c t i)
  have J (n i : ℕ) : ‖multiplier c t i * removed c n i‖ ≤ ‖multiplier c t i‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (removed_bound c n i)
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
    (multiplier_sum s v b h).norm F (Eventually.of_forall J)
end Phase

end
end MandelbrotArea.Periods.Susceptibility
