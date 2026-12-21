module

public import MandelbrotArea.SurgeryRotationMultiplier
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
# Finite coefficient equations for the twisted reciprocal derivatives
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


public lemma twist_sum (s : InfiniteReturns c) (b : ‖t‖ = 1)
    (z : ℂ) (a : ‖z‖ < 1) : Summable (fun i ↦ z^i * weightedTerm c t i) := by
  refine (determinant_terms s (show ‖z*t‖ < 1 by rwa [norm_mul,b,mul_one])).congr ?_
  intro i
  rw [weightedTerm,weightedTerm,mul_pow,mul_assoc]

public theorem coefficients (s : InfiniteReturns c) (v : Level c q U V)
    (b : ‖t‖ = 1) (h : t^q = 1) (n : ℕ) :
    weightedTerm c t n =
      ∑ i ∈ Finset.range (n+1), multiplier c t i * (dyn c (n-i))⁻¹ := by
  have H (z : ℂ) (a : ‖z‖ < 1) := radial (multiplier_sum s v b h) a.le
  have G : analyticSum (weightedTerm c t) =ᶠ[𝓝 0]
      fun z ↦ analyticSum (multiplier c t) z * determinant c z := by
    filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z p
    rw [multiplier_value s v b h (mem_ball_zero_iff.mp p)]
    unfold analyticSum determinant
    exact tsum_congr fun i ↦ by rw [weightedTerm,weightedTerm,mul_comm t z,mul_pow,mul_assoc]
  have e := coeff_congr G n
  rw [sum_coeff (twist_sum s b), coeff_mul (sum_analytic H (by simp))
    (determinant_analytic s 0 (mem_ball_self one_pos))] at e
  simpa only [sum_coeff H,determinant_coeff s] using e
end Phase

end
end MandelbrotArea.Periods.Susceptibility
