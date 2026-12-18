module

public import MandelbrotArea.RadialSumProjectShort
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
# The last nonzero leading Hankel minor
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
open scoped Matrix

@[expose] public def hankel (s : ListSpace) (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of (fun i j ↦ s (i.val+j.val))

@[expose] public def lower (v : Fin d → ℂ) : ℂ[X] :=
  ∑ i, C (v i) * X ^ i.val

public lemma lower_coeff (v : Fin d → ℂ) (i : Fin d) : (lower v).coeff i.val = v i := by
  rw [lower,finsetSum_coeff,Finset.sum_eq_single i]
  · rw [coeff_C_mul_X_pow,ite_eq_left rfl]
  · intro j _ h
    rw [coeff_C_mul_X_pow,ite_eq_right (fun t ↦ h (Fin.ext t.symm))]
  simp

public lemma lower_zero (v : Fin d → ℂ) (e : d ≤ j) : (lower v).coeff j = 0 := by
  rw [lower,finsetSum_coeff]
  exact Finset.sum_eq_zero fun i _ ↦ (coeff_C_mul_X_pow _ _ _).trans
    (ite_eq_right (ne_of_gt (i.isLt.trans_le e)))

public theorem matrix_equation (s : ListSpace) (v : Fin d → ℂ) (i : Fin d) :
    (hankel s d *ᵥ v) i = aeval shift (lower v) s i.val := by
  rw [lower,map_sum,LinearMap.sum_apply,Finset.sum_apply,Matrix.mulVec,dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hankel,Matrix.of_apply,map_mul,aeval_C,map_pow,aeval_X,Module.End.mul_apply,
    Module.algebraMap_end_apply,Pi.smul_apply,smul_eq_mul,shift_power,mul_comm]

public lemma kernel_zero (e : (minimal n).natDegree = d) {v : Fin d → ℂ}
    (h : hankel (allPairs n) d *ᵥ v = 0) : v = 0 := by
  have t : minimal n ∣ lower v := by
    apply (sample_iff e.le _).mp
    intro j l
    rw [eqn_eq]
    exact (matrix_equation _ v ⟨j,l⟩).symm.trans (congrFun h _)
  have u : lower v = 0 := by
    by_contra p
    have w := natDegree_le_of_dvd t p
    rw [e] at w
    exact (leadingCoeff_ne_zero.mpr p) (lower_zero v w)
  funext i
  rw [← lower_coeff v i,u,Polynomial.coeff_zero]
  rfl

public theorem regular (e : (minimal n).natDegree = d) :
    IsUnit (hankel (allPairs n) d).det := by
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  intro v w t
  exact sub_eq_zero.mp (kernel_zero e (by rw [Matrix.mulVec_sub,t,sub_self]))

public theorem singular_after (e : (minimal n).natDegree < d) :
    (hankel (allPairs n) d).det = 0 := by
  by_contra h
  have t := isUnit_iff_ne_zero.mpr h
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit] at t
  let v := fun i : Fin d ↦ (minimal n).coeff i.val
  have u : lower v = minimal n := by
    unfold lower v
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ C ((minimal n).coeff i) * X^i)]
    exact (as_sum_range_C_mul_X_pow' (minimal n) e).symm
  have b : v = 0 := by
    apply t
    rw [Matrix.mulVec_zero]
    funext i
    rw [matrix_equation,u,recurrence]
    rfl
  have y := congrFun b ⟨_,e⟩
  exact one_ne_zero ((monic n).coeff_natDegree.symm.trans y)

end TracePair.Project

end
end MandelbrotArea.Periods.RadialSum
