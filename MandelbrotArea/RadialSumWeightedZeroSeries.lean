module

public import MandelbrotArea.RadialSumWeightedZeroLayers
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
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
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Absolute convergence of the signed dyadic series
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Weighted
open MandelbrotArea.Periods.RadialSum.Affine
open scoped Classical

variable {χ : ℕ → ℝ} {t v u α β : ℝ} {f₀ : ↑components → ℝ}
namespace Zeros
open Candidate.Parity

public theorem regroup {ι : Type*} {F : ι → ℝ} {M : ℝ}
    (g : HasSum F M) (N : ι → ℕ) : HasSum (fun k ↦ tail N F k 0) M := by
  refine (g.tsum_fiberwise N).congr_fun fun k ↦ ?_
  rw [tsum_subtype,tail]
  refine tsum_congr fun i ↦ ?_
  simp [factor_zero,Set.indicator,ite_mul]

@[expose] public def X (k : ℕ) := masses k 0
@[expose] public def P (k : ℕ) := (1-oddWeight)*X k
@[expose] public def N (k : ℕ) := feed k 0
@[expose] public def C (k : ℕ) := pieces k 0

public theorem decompose (k : ℕ) : C k = P k - N k := by
  rw [C,P,X,N,feed]
  ring

public theorem areas : HasSum X (volume.real attracting - 3*π/8) :=
  regroup rest_total (fun U ↦ padicValNat 2 (period U))

public theorem positive_sum :
    HasSum P ((1-oddWeight)*(volume.real attracting - 3*π/8)) :=
  areas.mul_left _

public theorem corrections : HasSum C (pieces 0 1) := by
  have d : HasSum Affine.balance (pieces 0 1) := by simpa using Band.divisible 0
  exact regroup d (padicValNat 2)

public theorem negative_sum : HasSum N (feed 0 1) := by
  rw [feed,total]
  exact positive_sum.sub corrections

public theorem area_nonneg (k : ℕ) : 0 ≤ X k := by
  simpa [X] using (lower (k:=k) (S:=∅) (le_refl 0) zero_le_one (by simp))

public theorem positive_nonneg (k : ℕ) : 0 ≤ P k :=
  mul_nonneg (by linarith [odd_weight_bounds.2]) (area_nonneg _)

public theorem first : N 0 = π*oddBase := by
  rw [N,feed,odd_areas,pieces_zero le_rfl zero_le_one,start,oddSum]
  ring

public theorem next (k : ℕ) :
    N (k+1) = (1+oddWeight)/16*(X k + input k) +
      (if k = 0 then π/(30*fourth) else 0) := by
  rw [N,inflow k (left_mem_Icc.mpr zero_le_one),X]
  dsimp only [rate]
  norm_num

public theorem input_nonneg (k : ℕ) : 0 ≤ input k := by
  induction k with
  | zero => rw [input]; positivity
  | succ k h => rw [input]; exact div_nonneg (add_nonneg (area_nonneg _) h) (by norm_num)

public theorem negative_nonneg (k : ℕ) : 0 ≤ N k := by
  cases k with
  | zero =>
    rw [first]
    exact mul_nonneg Real.pi_pos.le (by linarith [odd_base_bounds.1])
  | succ k =>
    rw [next]
    have a := Affine.positive
    have b : 0 < 1+oddWeight := by linarith [odd_weight_bounds.1]
    have c := input_nonneg k
    have d := area_nonneg k
    split <;> positivity

public theorem evaluated :
    feed 0 1 = π*oddBase + ((1+oddWeight)/14*(volume.real attracting - 3*π/8 + π/2) +
      π/(30*fourth)) := by
  rw [feed_step zero_le_one le_rfl 0,← N,first,inflow 0 (right_mem_Icc.mpr zero_le_one)]
  simp only [rate,total,input,ite_true]
  ring

end Zeros

end Weighted

end
end MandelbrotArea.Periods.RadialSum
