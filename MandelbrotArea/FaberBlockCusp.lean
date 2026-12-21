module

public import MandelbrotArea.FaberBlockLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

public import Ray.Multibrot.Tail
/-!
# The original cusp obstruction survives the two-row cancellation
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ} {A : ℂ →L[ℝ] ℂ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
open Periods (critical critical_entire)
open Finset (range)
namespace Block
public lemma cost_nonneg (j : ℕ) : 0 ≤ cost j := by unfold cost amount;positivity

public lemma tail_split (m : ℕ) : (∑ j ∈ range (m+1), cost j) + π*areaTail m =
    π - volume.real MandelbrotArea.M := by
  rw [← cost_sum.tsum_eq,← cost_sum.summable.sum_add_tsum_compl (s:=range (m+1)),
    tsum_subtype,areaTail,← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro j
  by_cases p : m < j
  · rw [ite_eq_left p,indicator_of_mem (by simp;omega),cost,amount]
    ring
  rw [ite_eq_right p,indicator_of_notMem (by simp;omega),mul_zero]

public lemma tail_lower (p : 1 ≤ n) :
    π*areaTail (2^(n+1)) ≤ difference n - volume.real MandelbrotArea.M := by
  have e : width n ≤ 2^(n+1)+1 := by
    rw [pow_succ']
    have := width_eq n
    omega
  have b : prefixMass n ≤ ∑ j ∈ range (2^(n+1)+1), cost j := by
    unfold prefixMass
    rw [← Finset.sum_range_add_sum_Ico _ e]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ cost_nonneg _)
  linarith only [(bounds p).1,tail_split (2^(n+1)),b]

public theorem cusp :
    ∀ᶠ n : ℕ in atTop, π*(1/(2*10^8*(2*((n+1:ℕ):ℝ)+1)^6)) ≤
      difference n - volume.real MandelbrotArea.M := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually areaTail_pow_two_ge,
    eventually_ge_atTop 1] with n e p
  exact le_trans (mul_le_mul_of_nonneg_left e Real.pi_pos.le) (tail_lower p)
end Block
end
end MandelbrotArea.Faber
