module

public import MandelbrotArea.RadialSumLogCommonBoundary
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
# Finite evaluation of all reciprocal power movements up to the unit circle
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace LogMean

open Susceptibility
open TracePair (Node)
open TracePair.Arithmetic (count)

namespace Common

open Gap

@[expose] public def tail (j : ℕ) (z : ℂ) :=
  (1/(1-z/2)^(j+1) - ∑ i ∈ Finset.range (2*j+3),
    ((i+j).choose j:ℂ) * (z/2)^i) / (z/2)^(j+1)

@[expose] public def formula (j : ℕ) (z : ℂ) :=
  (∑ m ∈ Finset.range (j+2), aggregate j m m * z^m) - tail j z

public theorem tail_sum (j : ℕ) (l : ‖z‖ ≤ 1) :
    HasSum (fun m ↦ aggregate j (m+(j+2)) (m+(j+2)) * z^(m+(j+2))) (-tail j z) := by
  by_cases v : z = 0
  · subst z
    have t : tail j 0 = 0 := by
      rw [tail,zero_div,zero_pow (by omega : j+1 ≠ 0),div_zero]
    rw [t,neg_zero]
    exact hasSum_zero.congr_fun fun m ↦ by rw [zero_pow (by omega : m+(j+2) ≠ 0),mul_zero]
  have y := hasSum_choose_mul_geometric_of_norm_lt_one j
    (show ‖z/2‖ < 1 by rw [norm_div,Complex.norm_ofNat]; linarith)
  refine (((hasSum_nat_add_iff' (2*j+3)).mpr y).div_const ((z/2)^(j+1))).neg.congr_fun fun m ↦ ?_
  have r : m+(2*j+3) = m+(j+2)+(j+1) := by omega
  rw [aggregate,powers (dvd_refl _) (by omega) (by omega),
    show m+(2*j+3)+j=m+(j+2)+2*j+1 by omega,r,pow_add _ (m+(j+2)),
    ← mul_assoc,mul_div_cancel_right₀ _ (pow_ne_zero _ (div_ne_zero v (by norm_num))),
    div_eq_mul_inv z,mul_pow]
  ring

public theorem response (j : ℕ) (l : ‖z‖ ≤ 1) :
    HasSum (fun p ↦ change j p (z^p)) (formula j z) := by
  obtain ⟨a,b⟩ := simultaneous j l
  have y := ((hasSum_nat_add_iff' (j+2)).mpr b).unique (tail_sum j l)
  exact (show (∑' p, change j p (z^p)) = formula j z by
    rw [formula]
    linear_combination y) ▸ a.hasSum

public theorem boundary (j : ℕ) :
    HasSum (fun p ↦ change j p 1) (formula j 1) := by
  simpa only [one_pow] using response j (show ‖(1:ℂ)‖ ≤ 1 by simp)

end Common

end LogMean

end
end MandelbrotArea.Periods.RadialSum
