module

public import MandelbrotArea.RadialSumProjectRational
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
# One monic rational polynomial computes the order and diagonal simultaneously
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

open scoped Matrix
open Polynomial

@[expose] public def system (n d : ℕ) : Matrix (Fin d) (Fin d) ℚ :=
  Matrix.of (fun i j ↦ data n (i.val+j.val))

@[expose] public def degreeOf (n : ℕ) :=
  ((Finset.range (budget n+1)).filter (fun d ↦ (system n d).det ≠ 0)).sup id

public lemma system_eq (n d : ℕ) :
    (Rat.castHom ℂ).mapMatrix (system n d) = hankel (allPairs n) d := by
  ext i j
  exact data_eq _ _

public lemma det_eq (n d : ℕ) :
    ((system n d).det:ℂ) = (hankel (allPairs n) d).det := by
  change (Rat.castHom ℂ) (system n d).det = _
  rw [RingHom.map_det,system_eq]

public theorem degreeOf_eq (n : ℕ) : degreeOf n = (minimal n).natDegree := by
  rw [← degreeAt_eq (bounds n).2,degreeOf,degreeAt]
  congr 1
  ext i
  simp only [Finset.mem_filter,← det_eq,Rat.cast_ne_zero]

public lemma inverse_eq (e : (minimal n).natDegree = d) :
    (Rat.castHom ℂ).mapMatrix (system n d)⁻¹ = (hankel (allPairs n) d)⁻¹ := by
  have t : IsUnit (system n d).det := by
    rw [isUnit_iff_ne_zero,← Rat.cast_ne_zero (α:=ℂ),det_eq]
    exact (regular e).ne_zero
  symm
  apply Matrix.inv_eq_left_inv
  rw [← system_eq,← RingHom.map_mul,Matrix.nonsing_inv_mul _ t,RingHom.map_one]

@[expose] public def vector (n d : ℕ) :=
  (system n d)⁻¹ *ᵥ (fun i : Fin d ↦ -data n (i.val+d))

public theorem vector_eq (e : (minimal n).natDegree = d) (i : Fin d) :
    (vector n d i:ℂ) = ((hankel (allPairs n) d)⁻¹ *ᵥ rhs (allPairs n) d) i := by
  change (Rat.castHom ℂ) (((system n d)⁻¹ *ᵥ (fun j : Fin d ↦ -data n (j.val+d))) i) = _
  rw [RingHom.map_mulVec,← RingHom.mapMatrix_apply,inverse_eq e]
  have t : (Rat.castHom ℂ) ∘ (fun j : Fin d ↦ -data n (j.val+d)) = rhs (allPairs n) d := by
    funext j
    rw [comp_apply,map_neg]
    exact congrArg Neg.neg (data_eq _ _)
  rw [t]

@[expose] public def exactPolynomial (n : ℕ) : ℚ[X] :=
  (∑ i : Fin (degreeOf n), C (vector n (degreeOf n) i) * X^i.val) + X^(degreeOf n)

public theorem exactPolynomial_eq (n : ℕ) :
    (exactPolynomial n).map (Rat.castHom ℂ) = minimal n := by
  have t := (degreeOf_eq n).symm
  rw [← solve_eq t,exactPolynomial,Polynomial.map_add,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_sum,solve,lower]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X]
  exact congrArg (fun z : ℂ ↦ C z * X^i.val) (vector_eq t _)

end TracePair.Project

end
end MandelbrotArea.Periods.RadialSum
