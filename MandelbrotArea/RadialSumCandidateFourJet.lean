module

public import MandelbrotArea.RadialSumCandidateFourDisk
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
# Uniform cubic remainder for the sextic multiplier equation
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Four

/-- The candidate center and two nonconstant coefficients.
The moving disk radius is `r` and the fixed disk radius is `R`. -/
public structure Probe where
  c : ℂ
  u : ℂ
  v : ℂ
  r : ℝ
  R : ℝ

namespace Probe
variable (p : Probe)

@[expose] public def point (z : ℂ) := p.c + p.u*z + p.v*z^2
@[expose] public def center := p.c + shift p.u p.v
@[expose] public def a1 := 6*p.c^5+15*p.c^4+12*p.c^3+9*p.c^2+4*p.c
@[expose] public def a2 := 15*p.c^4+30*p.c^3+18*p.c^2+9*p.c+2
@[expose] public def a3 := 20*p.c^3+30*p.c^2+12*p.c+3
@[expose] public def a4 := 15*p.c^2+15*p.c+3
@[expose] public def a5 := 6*p.c+3
@[expose] public def b1 := (4*p.c^3+3*p.c^2-2*p.c)/16
@[expose] public def b2 := (6*p.c^2+3*p.c-1)/16
@[expose] public def b3 := (4*p.c+1)/16
@[expose] public def d1 := -p.c/128
@[expose] public def f0 := p.c^6+3*p.c^5+3*p.c^4+3*p.c^3+2*p.c^2+1
@[expose] public def f1 := p.a1*p.u + (p.c^4+p.c^3-p.c^2-3)/16
@[expose] public def f2 := p.a1*p.v + p.a2*p.u^2 + p.b1*p.u + (3-p.c^2)/256
@[expose] public def f3 := 2*p.a2*p.u*p.v + p.a3*p.u^3 + p.b1*p.v +
  p.b2*p.u^2 + p.d1*p.u - 1/4096

private lemma expand (s z : ℂ) :
    eqn (p.c+s) z =
      p.f0 + p.a1*s + p.a2*s^2 + p.a3*s^3 + s^4*(p.a4+p.a5*s+s^2) +
      z*((p.c^4+p.c^3-p.c^2-3)/16+p.b1*s+p.b2*s^2+s^3*(p.b3+s/16)) +
      z^2*((3-p.c^2)/256+p.d1*s-s^2/256)-z^3/4096 := by
  unfold eqn f0 a1 a2 a3 a4 a5 b1 b2 b3 d1
  ring

public lemma residual (t z : ℂ) :
    let s := p.u*z+p.v*z^2+t
    eqn (p.point z+t) z - p.a1*t =
      p.f0 + (p.f1 + (p.f2+p.f3*z)*z)*z +
      p.a2*(p.v^2*z^4+t*(p.u*z+p.v*z^2+s)) +
      p.a3*((p.v*z^2+t)*(s^2+s*(p.u*z)+(p.u*z)^2)) +
      s^4*(p.a4+p.a5*s+s^2) +
      z*(p.b1*t+p.b2*((p.v*z^2+t)*(s+p.u*z))+s^3*(p.b3+s/16)) +
      z^2*(p.d1*(p.v*z^2+t)-s^2/256) := by
  dsimp only
  rw [point,add_assoc,add_assoc,← add_assoc (p.u*z),expand]
  unfold f1 f2 f3
  ring

@[expose] public def loss (U V A2 A3 A4 A5 B1 B2 B3 D1 F0 F1 F2 F3 : ℝ) :=
  let T := U+V+p.r
  F0+F1+F2+F3+A2*(V^2+p.r*(U+V+T))+A3*((V+p.r)*(T^2+T*U+U^2))+
    T^4*(A4+A5*T+T^2)+(B1*p.r+B2*((V+p.r)*(T+U))+T^3*(B3+T/16))+
    (D1*(V+p.r)+T^2/256)

@[expose] public def error :=
  p.loss ‖p.u‖ ‖p.v‖ ‖p.a2‖ ‖p.a3‖ ‖p.a4‖ ‖p.a5‖ ‖p.b1‖ ‖p.b2‖
    ‖p.b3‖ ‖p.d1‖ ‖p.f0‖ ‖p.f1‖ ‖p.f2‖ ‖p.f3‖

end Probe

end Candidate.Four

end
end MandelbrotArea.Periods.RadialSum
