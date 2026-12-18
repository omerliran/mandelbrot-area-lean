module

public import MandelbrotArea.RadialSumLogLaurentDual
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
# Negative powers of the cubic algebraic function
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

namespace Post.Laurent

@[expose] public def main (m : ℕ) (z : ℂ) := Inverted.primitive m (core z)

@[expose] public def branch (m : ℕ) (z : ℂ) := -(1-z)^(m+1)/(m+1:ℂ)

public lemma main_analytic (m : ℕ) : AnalyticAt ℂ (main m) 0 :=
  (Inverted.primitive_analytic m (z:=1) one_ne_zero).comp_of_eq core_analytic core_zero

public lemma branch_deriv (m : ℕ) (z : ℂ) : deriv (branch m) z = (1-z)^m := by
  have t := ((((hasDerivAt_id' z).const_sub 1).fun_pow (m+1)).neg.div_const (m+1:ℂ))
  simp only [Pi.neg_apply] at t
  unfold branch
  rw [t.deriv,Nat.cast_succ,Nat.add_sub_cancel]
  have d := Inverted.number m
  field_simp

public lemma branch_local (m : ℕ) :
    (fun z ↦ main m (z*cubic z)) =ᶠ[𝓝 0] branch m := by
  filter_upwards [reversed.left] with z h
  rw [main,core,h,Inverted.primitive,inv_inv,branch]

public lemma coeff_main (e : j = n+1+m) :
    (j+1:ℂ)*coeff (main m) (j+1) =
      (2:ℂ)⁻¹^(j+1)*((n+1+2*j+1).choose j:ℂ) := by
  have d : AnalyticAt ℂ (fun z : ℂ ↦ (1-z)⁻¹^(n+1+j+1+1)) 0 :=
    ((analyticAt_const.fun_sub analyticAt_id).fun_inv (by norm_num)).fun_pow _
  rw [Reversion.invert cubic_analytic cubic_ne (main_analytic m) (branch_local m),
    show n+1+2*j+1=(n+1+j+1)+j by omega,← Reversion.binomial,← Reversion.scale d]
  apply coeff_congr
  filter_upwards [eventually_ne_nhds (by norm_num : (0:ℂ) ≠ 1)] with z h
  have u := sub_ne_zero.mpr h.symm
  rw [branch_deriv,cubic,mul_inv,mul_pow,← inv_pow,← pow_mul,
    show 2*(j+1) = m+(n+1+j+1+1) by omega,pow_add ((1-z)⁻¹) m,inv_pow (1-z) m,mul_left_comm]
  field_simp

public theorem main_fixed (M : Gap.Motion (n+1)) (m : ℕ) :
    coeff (M.reciprocal 1) (n+1+m+1) =
      (n+1:ℂ) * ((2:ℂ)^(m+1) * coeff (main m) (n+1+m+1)) := by
  have a := M.fixed_coeff (n+1+m)
  have b := coeff_main (n:=n) (m:=m) rfl
  apply mul_left_cancel₀ (Inverted.number (n+1+m))
  rw [a,Nat.cast_succ (n:=n),mul_left_comm _ (n+1:ℂ),
    mul_left_comm _ ((2:ℂ)^(m+1)),b,pow_add _ (n+1+m),pow_add _ (n+1),pow_succ (2:ℂ) m]
  rw [inv_pow (2:ℂ) m]
  field_simp

end Post.Laurent

end LogMean

end
end MandelbrotArea.Periods.RadialSum
