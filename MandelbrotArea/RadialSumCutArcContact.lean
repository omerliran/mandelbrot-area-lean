module

public import MandelbrotArea.RadialSumCutArcJets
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
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Exact prime-filter response from the first contact all the way to radius one quarter
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Cut

open Susceptibility Rotation Deform
open Real (circleAverage)
open Product (axis Positive particle)
variable {u v : ℂ} {r s M : ℝ}

namespace ArcArea

open Real (sin cos arccos arctan)
variable {t l θ : ℝ}

public lemma off_main (t : Inside a) (d : r ≤ 1/4) (v : p ≠ 1) :
    clipped p a r = 0 := by
  refine Finset.sum_eq_zero fun U e ↦ ?_
  have k : 1 < period U := by have := period_pos U;have := Collar.mem_block.mp e;omega
  have b : ball (0:ℂ) r ∩ domain U a = ∅ := by
    refine eq_empty_of_forall_notMem fun z u ↦ ?_
    have y := main_ball (ball_subset_ball d u.1)
    have l := domain_sub U t u.2
    exact (Set.disjoint_left.mp (components_disjoint U.property Affine.first.property
      (fun h ↦ k.ne (by rw [Subtype.ext h,Affine.first_period])))) l y
  rw [sectionArea,b,measureReal_empty]

public lemma prime_one (t : q.Prime) : weight q 1 = -2 := by
  rw [weight,ite_eq_right (mt Nat.dvd_one.mp t.ne_one)]

public theorem initial (t : q.Prime) (h : 0 ≤ r) (d : r ≤ 1/4) :
    Jump.signal q (kernelLog r) =
      -2 * formula 1 (‖Deform.radius q‖/2) (‖Deform.radius q‖^2/4) r := by
  have b := radius_inside t.pos
  rw [←(branch_sum t h).tsum_eq,tsum_eq_single 1 (fun p e ↦ by
    rw [off_main (b.pow p) d e,mul_zero]),pow_one,prime_one t,first b h]

public theorem remainder (t : q.Prime) (h : 0 ≤ r) :
    HasSum (fun j ↦ weight q (j+3) * clipped (j+3) (Deform.radius q ^ (j+3)) r)
      (Jump.signal q (kernelLog r) +
        2 * formula 1 (‖Deform.radius q‖/2) (‖Deform.radius q‖^2/4) r -
        weight q 2 * formula 0 1 (‖Deform.radius q‖^2/4) r) := by
  have b := radius_inside t.pos
  have e := (branch_sum t h).summable
  have d := e.sum_add_tsum_nat_add 3
  rw [(branch_sum t h).tsum_eq,Finset.sum_range_succ,Finset.sum_range_succ,
    Finset.sum_range_succ,Finset.sum_range_zero,clipped_zero,mul_zero,zero_add,zero_add,
    pow_one,prime_one t,first b h,second (b.pow 2) h,norm_pow] at d
  apply (summable_nat_add_iff 3).mpr e |>.hasSum_iff.mpr
  linarith

end ArcArea

end TracePair.Cut

end
end MandelbrotArea.Periods.RadialSum
