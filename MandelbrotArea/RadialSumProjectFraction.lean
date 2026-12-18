module

public import MandelbrotArea.RadialSumProjectPrincipal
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
# Reduced rational approximants from the projected moments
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
open scoped Classical

@[expose] public def exactNumerator (n : ℕ) : ℚ[X] :=
  form (exactPolynomial n) (data n)

public theorem exactNumerator_eq (n : ℕ) :
    (exactNumerator n).map (Rat.castHom ℂ) = form (minimal n) (allPairs n) := by
  rw [← exactPolynomial_eq,exactNumerator,form,form,natDegree_map_eq_of_injective
    (Rat.castHom ℂ).injective,Polynomial.map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have t : (Rat.castHom ℂ) (data n j) = allPairs n j := data_eq _ _
  rw [Polynomial.map_mul,Polynomial.map_C,t,Polynomial.map_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,coeff_map]

@[expose] public def fraction (n : ℕ) (z : ℂ) :=
  aeval z (exactNumerator n) / aeval z (exactPolynomial n)

public lemma fraction_eq (n : ℕ) (z : ℂ) :
    fraction n z = numerator (minimal n) (allPairs n) z / (minimal n).eval z := by
  rw [fraction,aeval_def,aeval_def,← eval_map,← eval_map]
  change ((exactNumerator n).map (Rat.castHom ℂ)).eval z /
    ((exactPolynomial n).map (Rat.castHom ℂ)).eval z = _
  rw [exactPolynomial_eq,exactNumerator_eq,form_eval]

@[expose] public def coefficientAt (A P : ℂ[X]) (a : ℂ) (j : ℕ) :=
  coeff (fun z ↦ A.eval (a+z) / (deflate P a).eval (a+z)) j

@[expose] public def residueAt (n : ℕ) (a : ℂ) :=
  coefficientAt ((exactNumerator n).map (Rat.castHom ℂ))
    ((exactPolynomial n).map (Rat.castHom ℂ)) a
    (rootMultiplicity a ((exactPolynomial n).map (Rat.castHom ℂ)) - 1)

public theorem residue_site {t : Label} (h : t ∈ pairs n) :
    residueAt n (site t) = piece n t 0 := by
  rw [residueAt,exactPolynomial_eq,exactNumerator_eq,count_site h,coefficientAt]
  simp only [form_eval]
  have l : length n t-1 < length n t := by unfold length; omega
  have d := principal h l
  rw [Nat.sub_self,translated,pow_zero,Module.End.one_apply] at d
  exact d

public theorem genuine_pole {t : Label} (h : t ∈ pairs n) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ F 0 ≠ 0 ∧
      (∀ᶠ z in 𝓝[≠] (0:ℂ), fraction n (site t+z) = F z / z^length n t) ∧
      coeff F (length n t-1) = residueAt n (site t) := by
  have e := (monic n).ne_zero
  refine ⟨germ (minimal n) (allPairs n) (site t),analytic_germ e _ _,?_,?_,?_⟩
  · rw [germ,add_zero,← form_eval]
    exact div_ne_zero (no_cancellation h) (nonsingular e _)
  · apply Eventually.of_forall
    intro z
    rw [fraction_eq,germ]
    conv_lhs => arg 2; arg 2; rw [← inflate (minimal n) (site t)]
    rw [eval_mul,eval_pow,eval_sub,eval_X,eval_C,add_sub_cancel_left,count_site h]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  rw [residueAt,exactPolynomial_eq,exactNumerator_eq,count_site h,coefficientAt]
  simp only [form_eval]
  rfl

end TracePair.Project

end
end MandelbrotArea.Periods.RadialSum
