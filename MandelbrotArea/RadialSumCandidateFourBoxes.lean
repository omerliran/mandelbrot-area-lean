module

public import MandelbrotArea.RadialSumCandidateFourCertify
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
# Validated rational probes for the period-four sextic
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Four

open Probe

@[expose] public def p0 : Probe :=
  ⟨⟨0.28227139,0.53006062⟩,⟨-0.03319686,-0.02879264⟩,
    ⟨0.00082171,-0.00133635⟩,0.00096,0.04503⟩

set_option maxHeartbeats 2000000 in
public theorem valid0 : p0.Valid := by
  apply Probe.certify p0 0.04395 0.00157 4.4 9.924 15.411 13.135 5.67 0.128 0.229 0.188 0.005 0.000548
  · norm_num [p0]
  · intro e
    have h := congrArg Complex.re e
    norm_num [p0] at h
  all_goals
    norm_num [p0,Bound,Probe.loss,a1,a2,a3,a4,a5,b1,b2,b3,d1,f0,f1,f2,f3,
      Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
      Complex.div_re,Complex.div_im,pow_succ]

@[expose] public def p1 : Probe :=
  ⟨⟨-0.15652017,1.03224711⟩,⟨0.0034589,-0.00245474⟩,
    ⟨-0.00152469,0.0013018⟩,0.00066,0.00652⟩

set_option maxHeartbeats 2000000 in
public theorem valid1 : p1.Valid := by
  apply Probe.certify p1 0.00425 0.00201 7.1 20.619 26.9 18.359 6.528 0.449 0.488 0.26 0.009 0.001061
  · norm_num [p1]
  · intro e
    have h := congrArg Complex.re e
    norm_num [p1] at h
  all_goals
    norm_num [p1,Bound,Probe.loss,a1,a2,a3,a4,a5,b1,b2,b3,d1,f0,f1,f2,f3,
      Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
      Complex.div_re,Complex.div_im,pow_succ]

@[expose] public def p2 : Probe :=
  ⟨⟨-1.31070264,0⟩,⟨0.05898011,0⟩,
    ⟨0.00165048,0⟩,0.0006,0.05969⟩

set_option maxHeartbeats 2000000 in
public theorem valid2 : p2.Valid := by
  apply Probe.certify p2 0.05899 0.00166 4.2 2.155 6.225 9.109 4.865 0.077 0.336 0.266 0.011 0.000296
  · norm_num [p2]
  · intro e
    have h := congrArg Complex.re e
    norm_num [p2] at h
  all_goals
    norm_num [p2,Bound,Probe.loss,a1,a2,a3,a4,a5,b1,b2,b3,d1,f0,f1,f2,f3,
      Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
      Complex.div_re,Complex.div_im,pow_succ]

@[expose] public def p3 : Probe :=
  ⟨⟨-1.94079981,0⟩,⟨0.00049581,0⟩,
    ⟨-0.00024452,0⟩,0.0001,0.00081⟩

set_option maxHeartbeats 2000000 in
public theorem valid3 : p3.Valid := by
  apply Probe.certify p3 0.0005 0.00025 13.9 45.842 53.497 30.389 8.645 0.879 0.987 0.423 0.016 0.000033
  · norm_num [p3]
  · intro e
    have h := congrArg Complex.re e
    norm_num [p3] at h
  all_goals
    norm_num [p3,Bound,Probe.loss,a1,a2,a3,a4,a5,b1,b2,b3,d1,f0,f1,f2,f3,
      Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
      Complex.div_re,Complex.div_im,pow_succ]

end Candidate.Four

end
end MandelbrotArea.Periods.RadialSum
