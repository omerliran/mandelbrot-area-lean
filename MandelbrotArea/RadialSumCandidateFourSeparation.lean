module

public import MandelbrotArea.RadialSumCandidateFourBoxes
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
import Mathlib.Tactic.FinCases

/-!
# Separating six fixed disks for all multipliers
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Four

@[expose] public def item : Fin 6 → Probe := ![p0,p1,p2,p3,p0.reflect,p1.reflect]

public theorem valid (i : Fin 6) : (item i).Valid := by
  fin_cases i
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
  · exact valid0.reflect
  · exact valid1.reflect

public theorem radii (i : Fin 6) : (item i).R ≤ 0.06 := by
  fin_cases i <;> norm_num [item,p0,p1,p2,p3,Probe.reflect]

@[expose] public def box (i : Fin 6) := closedBall (item i).center (item i).R

public lemma near {i : Fin 6} (h : c ∈ box i) : dist c (item i).c ≤ 0.09 := by
  have a := valid i
  have k : 2*‖(item i).v‖ ≤ (item i).R - (item i).r := by
    apply le_of_sq_le_sq _ a.width
    nlinarith [a.cover,sq_nonneg ‖(item i).u‖]
  have b : dist (item i).center (item i).c = ‖(item i).v‖ := by
    rw [dist_eq_norm,Probe.center,add_sub_cancel_left,norm_shift a.regular]
  apply le_trans (dist_triangle c (item i).center _)
  rw [b]
  have d : dist c (item i).center ≤ (item i).R := mem_closedBall.mp h
  linarith [radii i,a.radius]

set_option maxHeartbeats 1000000 in
public lemma separated {i j : Fin 6} (h : i ≠ j) : 0.2 ≤ dist (item i).c (item j).c := by
  rw [dist_eq_norm]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Complex.sq_norm]
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim |
    norm_num [item,p0,p1,p2,p3,Probe.reflect,Complex.normSq_apply]

public lemma exclusive {i j : Fin 6} (a : c ∈ box i) (b : c ∈ box j) : i = j := by
  by_contra h
  have v := dist_triangle (item i).c c (item j).c
  rw [dist_comm _ c] at v
  linarith [near a,near b,separated h]

end Candidate.Four

end
end MandelbrotArea.Periods.RadialSum
