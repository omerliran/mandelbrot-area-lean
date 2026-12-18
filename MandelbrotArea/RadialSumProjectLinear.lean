module

public import MandelbrotArea.RadialSumProjectHankel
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
# Reconstruction by a single finite Hankel solve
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
open scoped Matrix Classical

@[expose] public def degreeAt (s : ListSpace) (m : ℕ) :=
  ((Finset.range (m+1)).filter (fun d ↦ (hankel s d).det ≠ 0)).sup id

public theorem degreeAt_eq (e : (minimal n).natDegree ≤ m) :
    degreeAt (allPairs n) m = (minimal n).natDegree := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i h
    exact le_of_not_gt (fun u ↦ (Finset.mem_filter.mp h).2 (singular_after u))
  exact Finset.le_sup (f:=id) (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le e),(regular rfl).ne_zero⟩)

@[expose] public def rhs (s : ListSpace) (d : ℕ) (i : Fin d) := -s (i.val+d)

@[expose] public def solve (s : ListSpace) (d : ℕ) :=
  lower ((hankel s d)⁻¹ *ᵥ rhs s d) + X^d

public lemma expand (e : (minimal n).natDegree = d) :
    lower (fun i : Fin d ↦ (minimal n).coeff i.val) + X^d = minimal n := by
  unfold lower
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ C ((minimal n).coeff i) * X^i),← e]
  have t := as_sum_range_C_mul_X_pow (minimal n)
  rw [Finset.sum_range_succ,(monic n).coeff_natDegree,map_one,one_mul] at t
  exact t.symm

public theorem solve_eq (e : (minimal n).natDegree = d) :
    solve (allPairs n) d = minimal n := by
  let v := fun i : Fin d ↦ (minimal n).coeff i.val
  have h : hankel (allPairs n) d *ᵥ v = rhs (allPairs n) d := by
    funext i
    have t : aeval shift (lower v + X^d) (allPairs n) i.val = 0 := by
      rw [expand e,recurrence]
      rfl
    rw [map_add,LinearMap.add_apply,Pi.add_apply,aeval_X_pow,shift_power] at t
    rw [matrix_equation]
    exact eq_neg_of_add_eq_zero_left t
  rw [solve,← h,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (regular e),Matrix.one_mulVec]
  exact expand e

@[expose] public def polynomial (n : ℕ) (s : ListSpace) :=
  solve s (degreeAt s (budget n))

public theorem polynomial_eq (n : ℕ) : polynomial n (allPairs n) = minimal n := by
  rw [polynomial,degreeAt_eq (bounds n).2]
  exact solve_eq rfl

@[expose] public def diagonal (n : ℕ) (s : ListSpace) :=
  evaluate (test n (polynomial n s)) s

public theorem diagonal_eq (n : ℕ) : (diagonal n (allPairs n)).re = row n := by
  rw [diagonal,polynomial_eq,compact]

end TracePair.Project

end
end MandelbrotArea.Periods.RadialSum
