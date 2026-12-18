module

public import MandelbrotArea.RadialSumChebyshevTotal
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
# Infinite products over all chart endpoints
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Chebyshev

open Susceptibility
open Lauricella (K)

public theorem all (u : 0 < q) (l : ‖z‖ ≤ 1) :
    HasProd (fun p ↦ ∏ i ∈ Finset.range q, ∏ U ∈ Collar.block p,
      ((2:ℂ)+extended U (turn q i (z^p)))/(2+extended U 0)) (rational q z) := by
  rw [← exp_signed u l]
  refine (sum_logs u l).cexp.congr_fun fun p ↦ ?_
  rw [comp_apply,grouped,Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have b : ‖z^p‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) l
  rw [← product fast_tip.repelling p (turn_bound u b i)]
  refine Finset.prod_congr rfl fun U _ ↦ ?_
  have e (x : ℂ) : -2-x=-(2+x) := by ring
  rw [e,e,neg_div_neg_eq]

public lemma rational_end (u : 0 < q) :
    rational q 1 = (1+second q)*(1-extra q) := by
  have d : 1-second q ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ (second_lt u).ne' (by rw [← h,norm_one])
  have v : fourth q = second q ^ 2 := by
    rw [fourth,second,pow_right_comm (2:ℂ)⁻¹ q 2,inv_pow (2:ℂ) 2]; norm_num
  rw [rational,one_pow,mul_one,mul_one,mul_one,div_eq_iff d,v]
  ring

public theorem roots_product (u : 0 < q) :
    HasProd (fun p ↦ ∏ i ∈ Finset.range q, ∏ U ∈ Collar.block p,
      ((2:ℂ)+extended U (rotor q ^ i))/(2+extended U 0)) ((1+second q)*(1-extra q)) := by
  simpa only [rational_end u,one_pow,turn,one_mul] using all u (show ‖(1:ℂ)‖ ≤ 1 by simp)

public theorem first_product :
    HasProd (fun p ↦ ∏ U ∈ Collar.block p, ((2:ℂ)+extended U 1)/(2+extended U 0))
      (3/2:ℂ) := by
  have h := roots_product (by decide : 0 < 1)
  norm_num [second,extra] at h
  convert h using 1
  norm_num

end TracePair.Chebyshev

end
end MandelbrotArea.Periods.RadialSum
