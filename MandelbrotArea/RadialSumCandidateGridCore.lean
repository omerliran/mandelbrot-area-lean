module

public import MandelbrotArea.RadialSumCandidateOrbitMass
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
# Rounded Gaussian arithmetic for many period certificates
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Grid

/-- The radius is `1/J`. Gaussian coordinates are stored in units of `1/L`. -/
@[expose] public def J (h : ℕ) : ℕ := 2^48 * (2^10)^h
@[expose] public def pad : ℕ := 2^64
@[expose] public def H : ℕ := 10^12
@[expose] public def L (h : ℕ) : ℕ := pad * J h ^ 2
@[expose] public def margin (h : ℕ) : ℕ := pad * J h

public structure G where
  x : ℤ
  y : ℤ

@[expose] public def G.sq (p : G) := p.x.natAbs^2+p.y.natAbs^2
@[expose] public def G.mul (p : G) (h : ℕ) (q : G) : G :=
  ⟨(p.x*q.x-p.y*q.y)/L h,(p.x*q.y+p.y*q.x)/L h⟩
@[expose] public def G.add (p q : G) : G := ⟨p.x+q.x,p.y+q.y⟩
@[expose] public def G.double (p : G) : G := ⟨2*p.x,2*p.y⟩
@[expose] public def unit (h : ℕ) : G := ⟨L h,0⟩

public structure State where
  a : G
  d : G
  j : G

@[expose] public def State.step (s : State) (h : ℕ) (c : G) : State :=
  ⟨(s.a.mul h s.a).add c, (s.a.mul h s.d).double.add (unit h),
    (s.a.mul h s.j).double⟩

@[expose] public def State.good (s : State) (h t : ℕ) : Bool :=
  decide (s.a.sq ≤ pad^2) &&
  decide (L h ^ 2 ≤ 10000*s.d.sq) &&
  decide (L h ^ 2 ≤ 10000*s.j.sq) &&
  decide (4*t*(H*s.d.sq+L h ^ 2)*(H*s.j.sq+L h ^ 2) ≤ H^3*L h ^ 4)

@[expose] public def run (h : ℕ) (c : G) (t : ℕ) (s : State) : ℕ → Bool
  | 0 => s.good h t
  | n+1 => decide (L h ^ 2 ≤ H*s.a.sq) && decide (s.a.sq ≤ 9*L h ^ 2) &&
      run h c t (s.step h c) n

public structure Seed where
  n : ℕ
  c : G
  t : ℕ

@[expose] public def Seed.check (u : Seed) (h : ℕ) (x : ℤ) : Bool :=
  decide (x + margin h < u.c.x) && decide ((margin h:ℤ) < u.c.y) &&
  decide (4 ≤ u.n) && decide (u.n ≤ h) && decide (u.n % 2 = 0) &&
  run h u.c u.t ⟨u.c,unit h,unit h⟩ u.n

@[expose] public def check (h : ℕ) (x : ℤ) : List Seed → Bool
  | [] => true
  | u::us => u.check h x && check h (u.c.x+margin h) us

@[expose] public def total : List Seed → ℕ
  | [] => 0
  | u::us => u.t + total us

end Candidate.Grid

end
end MandelbrotArea.Periods.RadialSum
