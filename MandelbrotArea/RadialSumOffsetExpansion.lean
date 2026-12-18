module

public import MandelbrotArea.RadialSumOffsetDenominator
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
# A finite rational numerator for each normalized channel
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

public lemma row_const (m : ℕ) :
    PowerSeries.constantCoeff (rowSeries m) = if m = 0 then 1 else 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,rowSeries,
    PowerSeries.coeff_rescale,pow_zero,one_mul,table_coeff]
  exact Project.constant _

public lemma scaled_const (m : ℕ) : cf 0 (scaled m) = 0 := by
  have t := congrArg PowerSeries.constantCoeff (scaled_eq m)
  rw [map_sum,map_mul,map_natCast,row_const,Finset.sum_eq_single_of_mem m
    (Finset.mem_range.mpr (by omega))] at t
  · rw [map_mul,row_const,Nat.sub_self,ite_eq_left rfl,mul_one] at t
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,t]
    split_ifs with h
    · subst m; simp
    rw [mul_zero]
  intro i h v
  rw [Finset.mem_range] at h
  rw [map_mul,row_const,ite_eq_right (by omega),mul_zero]

@[expose] public def normalized (m n : ℕ) :=
  (-2:ℚ)^n * Project.input n (n+m)

@[expose] public def series (m : ℕ) : PowerSeries ℚ := PowerSeries.mk fun n ↦
  match n with
  | 0 => 0
  | i+1 => (-2:ℚ)*m*normalized m i

public theorem series_eq (m : ℕ) :
    PowerSeries.map (Rat.castHom ℂ) (series m) = scaled m := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map,series,PowerSeries.coeff_mk]
  cases n with
  | zero => rw [scaled_const]; exact map_zero (Rat.castHom ℂ)
  | succ i =>
    change (((-2:ℚ)*m*normalized m i:ℚ):ℂ) = _
    rw [normalized,scaled_coeff]
    push_cast
    rw [Project.input_eq,pow_succ]
    ring

@[expose] public def num (m j : ℕ) :=
  cf j (series m * (1-PowerSeries.X)^m)

public theorem num_eq (m j : ℕ) : (num m j:ℂ) = cf j (cleared m) := by
  change (Rat.castHom ℂ) (cf j (series m * (1-PowerSeries.X)^m)) = _
  rw [← PowerSeries.coeff_map,map_mul,series_eq,map_pow,map_sub,
    map_one,PowerSeries.map_X,cleared]

public theorem num_zero (h : 2*m < j) : num m j = 0 := by
  apply (Rat.castHom ℂ).injective
  rw [map_zero]
  exact (num_eq _ _).trans (degree m j h)

public theorem expand (m : ℕ) : series (m+1) =
    (series (m+1) * (1-PowerSeries.X)^(m+1)) *
      (PowerSeries.mk fun i ↦ ((m+i).choose m:ℚ)) := by
  rw [← PowerSeries.mk_one_pow_eq_mk_choose_add,mul_assoc,← mul_pow,
    mul_comm (1-PowerSeries.X:PowerSeries ℚ),PowerSeries.mk_one_mul_one_sub_eq_one,one_pow,mul_one]

end TracePair.Offset

end
end MandelbrotArea.Periods.RadialSum
