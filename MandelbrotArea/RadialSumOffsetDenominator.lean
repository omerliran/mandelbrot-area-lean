module

public import MandelbrotArea.RadialSumOffsetSupport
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
# A fixed offset has one possible pole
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

@[expose] public def cleared (m : ℕ) := scaled m * (1-PowerSeries.X)^m

public lemma scaled_zero : scaled 0 = 0 := by
  rw [scaled,quotient]
  simp

public lemma cleared_succ (m : ℕ) :
    cleared (m+1) = ((m+1:ℕ):First)*rowSeries (m+1)*(1-PowerSeries.X)^m -
      ∑ i ∈ Finset.range (m+1), scaled i * rowSeries (m+1-i) * (1-PowerSeries.X)^m := by
  have t := scaled_eq (m+1)
  rw [Finset.sum_range_succ,Nat.sub_self,base_row] at t
  rw [cleared,pow_succ',← mul_assoc,eq_sub_of_add_eq' t,sub_mul,Finset.sum_mul]

public theorem degree (m : ℕ) : Limited (2*m) (cleared m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      rw [cleared,scaled_zero,zero_mul]
      exact Limited.zero _
    | succ m =>
      rw [cleared_succ]
      apply Limited.sub
      · exact (((Limited.row _).scale _).mul (Limited.pow _)).mono (by omega)
      apply Limited.sum
      intro i h
      have e := Finset.mem_range.mp h
      rw [show scaled i * rowSeries (m+1-i) * (1-PowerSeries.X)^m =
          cleared i * rowSeries (m+1-i) * (1-PowerSeries.X)^(m-i) by
            unfold cleared
            rw [show (1-PowerSeries.X:First)^m=(1-PowerSeries.X)^i*(1-PowerSeries.X)^(m-i) by
              rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ e)]]
            ring]
      exact (((ih _ e).mul (Limited.row _)).mul (Limited.pow _)).mono (by omega)

public lemma scaled_coeff (m n : ℕ) :
    cf (n+1) (scaled m) = (-2:ℂ)^(n+1) * (m:ℂ) * Project.channel n (n+m) := by
  rw [scaled,PowerSeries.coeff_rescale,Project.channel_eq,ite_eq_left (by omega),
    Nat.add_sub_cancel_left]
  have t := switch m (n+1)
  rw [Nat.cast_add,Nat.cast_one] at t
  have e : Susceptibility.leading n = logEntry (n+1) := rfl
  rw [e]
  have d : (n+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp
  linear_combination -t

end TracePair.Offset

end
end MandelbrotArea.Periods.RadialSum
