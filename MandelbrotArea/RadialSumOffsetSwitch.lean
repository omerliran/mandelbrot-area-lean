module

public import MandelbrotArea.RadialSumOffsetOrbit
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
public import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Interchanging the two formal Euler derivatives
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Offset

open Susceptibility
open LogMean.Post.Laurent (First Double)
open LogMean.Post
open Project (channel allPairs)

local notation "cf" => PowerSeries.coeff

public lemma table_nonzero : table ≠ 0 := by
  intro e
  have d := base_coeff 0
  rw [e,map_zero,map_zero,ite_eq_left rfl] at d
  exact zero_ne_one d

public lemma invertible : PowerSeries.constantCoeff (cf 0 table) ≠ 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,base_coeff,ite_eq_left rfl]
  exact one_ne_zero

@[expose] public def quotient (m : ℕ) : First :=
  ((m:First)*cf m table - ∑ i : Fin m, quotient i.val * cf (m-i.val) table) * (cf 0 table)⁻¹
termination_by m
decreasing_by exact i.isLt

public theorem quotient_eq (m : ℕ) :
    ∑ i ∈ Finset.range (m+1), quotient i * cf (m-i) table = (m:First)*cf m table := by
  have e := quotient.eq_1 m
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ quotient i * cf (m-i) table)] at e
  rw [Finset.sum_range_succ,Nat.sub_self,e,mul_assoc,PowerSeries.inv_mul_cancel _ invertible,
    mul_one,add_sub_cancel]

public lemma dual_equation :
    (PowerSeries.mk quotient : Double) * table = Laurent.left table := by
  apply PowerSeries.ext
  intro m
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Laurent.left_coeff]
  simp only [PowerSeries.coeff_mk,quotient_eq]

public theorem switch (m n : ℕ) :
    (m:ℂ)*coeff (logEntry n) m = (n:ℂ)*cf n (quotient m) := by
  have t := Laurent.compatibility table_nonzero moment_equation dual_equation
  have e := congrArg (fun P : Double ↦ cf n (cf m P)) t
  rw [Laurent.left_coeff,PowerSeries.coeff_natCast_mul,moments,Laurent.collect_eq,
    Laurent.right_coeff,euler_coeff,PowerSeries.coeff_mk] at e
  exact e

@[expose] public def scaled (m : ℕ) := PowerSeries.rescale (-2:ℂ) (quotient m)
@[expose] public def rowSeries (m : ℕ) := PowerSeries.rescale (-2:ℂ) (cf m table)

public theorem scaled_eq (m : ℕ) :
    ∑ i ∈ Finset.range (m+1), scaled i * rowSeries (m-i) = (m:First)*rowSeries m := by
  have e := congrArg (PowerSeries.rescale (-2:ℂ)) (quotient_eq m)
  rw [map_mul,map_natCast,map_sum] at e
  simp only [map_mul] at e
  exact e

public theorem base_row : rowSeries 0 = 1 - PowerSeries.X := by
  ext n
  rw [rowSeries,PowerSeries.coeff_rescale,base_coeff,map_sub,PowerSeries.coeff_one,
    PowerSeries.coeff_X]
  split_ifs with d e
  all_goals try subst n
  all_goals norm_num at *

end TracePair.Offset

end
end MandelbrotArea.Periods.RadialSum
