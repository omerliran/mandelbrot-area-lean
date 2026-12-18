module

public import MandelbrotArea.RadialSumLogLaurentQuotient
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
# The shifted test moments have finite order at every center
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Project

open Susceptibility
open Lauricella (K)

open Polynomial

public abbrev ListSpace := ℕ → ℂ
public abbrev Op := Module.End ℂ ListSpace

@[expose] public def shift : Op where
  toFun s j := s (j+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[expose] public def delta (a : ℂ) : Op := aeval shift (X - C a)

public lemma delta_apply (a : ℂ) (s : ListSpace) (j : ℕ) :
    delta a s j = s (j+1) - a*s j := by
  rw [delta,map_sub,aeval_X,aeval_C,LinearMap.sub_apply,Module.algebraMap_end_apply]
  rfl

@[expose] public def localTrace (n : ℕ) (a : ℂ) (j : ℕ) :=
  tested n a (fun x ↦ x^j) / (n+1:ℂ)

@[expose] public def basis (n : ℕ) (a : ℂ) (j : ℕ) (u : ℂ) :=
  numerator (n+1) a u * (a+u)^j

public lemma basis_analytic (n : ℕ) (a : ℂ) (j : ℕ) : AnalyticAt ℂ (basis n a j) 0 :=
  (numerator_analytic _ _).fun_mul ((analyticAt_const.fun_add analyticAt_id).fun_pow _)

public lemma evolution (n : ℕ) (a : ℂ) (i j : ℕ) :
    (delta a ^ i) (localTrace n a) j = coeff (fun u ↦ u^i * basis n a j u) n / (n+1:ℂ) := by
  induction i generalizing j with
  | zero =>
    rw [pow_zero,Module.End.one_apply]
    simp only [localTrace,tested,pow_zero,one_mul,basis]
  | succ i ih =>
    rw [pow_succ',Module.End.mul_apply,delta_apply,ih,ih,← mul_div_assoc,← sub_div]
    have t (j : ℕ) : AnalyticAt ℂ (fun u ↦ u^i * basis n a j u) 0 :=
      (analyticAt_id.fun_pow _).fun_mul (basis_analytic n a j)
    rw [sub_eq_add_neg,neg_eq_neg_one_mul,← mul_assoc,← Reversion.scale (t j),
      ← coeff_add (t _) (analyticAt_const.fun_mul (t _))]
    congr 2
    funext u
    rw [basis,basis,pow_succ,pow_succ]
    ring

public theorem vanishes (n : ℕ) (a : ℂ) :
    (delta a ^ (n+1)) (localTrace n a) = 0 := by
  funext j
  rw [evolution,coeff_shift (basis_analytic n a j),ite_eq_right (by omega),zero_div]
  rfl

end TracePair.Project

end
end MandelbrotArea.Periods.RadialSum
