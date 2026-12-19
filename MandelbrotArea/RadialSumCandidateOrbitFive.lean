module

public import MandelbrotArea.RadialSumCandidateOrbitStep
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
# Two period-five center certificates and their reflections
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Orbit

namespace Five

@[expose] public def c0 : ℂ := ⟨-0.504340175446244,0.562765761452982⟩
@[expose] public def c1 : ℂ := ⟨0.3795135880159237,0.3349323055974976⟩

local macro "box_num" : tactic =>
  `(tactic| norm_num [c0,c1,Four.Probe.Bound,Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im,pow_two])

set_option maxHeartbeats 1700000 in
public theorem root0 : Certified c0 0.0000001 4 25.78008 := by
  have h₀ := initial c0 0.0000001
  have h₁ := roundStep h₀ ⟨-0.5666864651408504,-0.004885004279690075⟩ ⟨-0.008680350892487976,1.125531522905964⟩
    0.7556887302073 1.0000010000001 0.00000000001
    0.0000002511482 0.0000002000106 0.0000000000102 1.5113791717924
    (by box_num) (by box_num) (by box_num) (by box_num) (by box_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₂ := roundStep h₁ ⟨-0.18323048893922428,0.5683022930678929⟩ ⟨1.0208345273395358,-1.2755621531378394⟩
    0.5667080865454 1.1255661203774 0.00000000001
    0.000000384666 0.0000007920741 0.0000000000218 1.7130240691649
    (by box_num) (by box_num) (by box_num) (by box_num) (by box_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₃ := roundStep h₂ ⟨-0.7937342596755621,0.35450514740475725⟩ ⟨2.0757137740167755,1.6277289594435058⟩
    0.5971110629234 1.6337586348825 0.00000000001
    0.0000005593875 0.0000022028282 0.0000000000363 2.0457346091218
    (by box_num) (by box_num) (by box_num) (by box_num) (by box_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₄ := roundStep h₃ 0 ⟨-3.449206860840169,-1.1122660462969245⟩
    0.8693040238583 2.6378216682028 0.00000000001
    0.0000010725671 0.0000067810032 0.0000000000736 3.5567365003614
    (by box_num) (by box_num) (by box_num) (by box_num) (by box_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact finish h₄ 3.5516265066921178 3.6241123044069 25.78008
    (by norm_num) (by box_num) (by box_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 1700000 in
public theorem root1 : Certified c1 0.0000001 4 42.22626 := by
  have h₀ := initial c1 0.0000001
  have h₁ := roundStep h₀ ⟨0.4113645021717885,0.5891550276770019⟩ ⟨1.7590271760318474,0.6698646111949952⟩
    0.5061726239559 1.0000010000001 0.00000000001
    0.0000002012449 0.0000002000106 0.0000000000102 1.0123464602574
    (by box_num) (by box_num) (by box_num) (by box_num) (by box_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₂ := roundStep h₁ ⟨0.20163069502587824,0.8196472349222099⟩ ⟨1.6578944700531126,2.623796453772739⟩
    0.7185578841914 1.8822598888423 0.00000000001
    0.0000003892228 0.0000010450401 0.0000000000248 1.4548609234212
    (by box_num) (by box_num) (by box_num) (by box_num) (by box_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₃ := roundStep h₂ ⟨-0.2516530645230819,0.6654643889043066⟩ ⟨-2.6326101881143122,3.7758530415049765⟩
    0.8440840905065 3.1036979831352 0.00000000001
    0.0000007570846 0.0000041802786 0.0000000000522 2.4560535073001
    (by box_num) (by box_num) (by box_num) (by box_num) (by box_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₄ := roundStep h₃ 0 ⟨-2.700382630647846,-5.404226638280539⟩
    0.7114584528478 4.6030147695867 0.00000000001
    0.0000011772804 0.0000129179617 0.000000000085 3.4947672704748
    (by box_num) (by box_num) (by box_num) (by box_num) (by box_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact finish h₄ 5.920508569893067 6.0413413167365 42.22626
    (by norm_num) (by box_num) (by box_num) (by norm_num) (by norm_num)

end Five

end Candidate.Orbit

end
end MandelbrotArea.Periods.RadialSum
