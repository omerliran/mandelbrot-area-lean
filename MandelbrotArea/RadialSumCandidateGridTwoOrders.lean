module

public import MandelbrotArea.RadialSumCandidateGridBlocks
public import MandelbrotArea.RadialSumCandidateOrbitQuadratic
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
# Fixed-point arithmetic for the first two inverse coefficients
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Grid

namespace Blocks

public structure JetState where
  s : State
  e : G
  b : G

@[expose] public def baseState (h : ℕ) (c : G) : JetState :=
  ⟨⟨c,unit h,unit h⟩,⟨0,0⟩,⟨0,0⟩⟩

@[expose] public def JetState.next (w : JetState) (h : ℕ) (c : G) : JetState :=
  ⟨w.s.step h c,
    (w.s.a.mul h w.e).double.add (w.s.d.mul h w.s.d),
    (w.s.a.mul h w.b).double.add (w.s.d.mul h w.s.j).double⟩

@[expose] public def fits (h : ℕ) (p : G) := decide (p.sq ≤ 100000^2 * L h^2)

@[expose] public def JetState.limits (w : JetState) (h : ℕ) :=
  fits h w.s.a && fits h w.s.d && fits h w.s.j && fits h w.e && fits h w.b

@[expose] public def JetState.prod (w : JetState) (h : ℕ) := w.s.d.mul h w.s.j

@[expose] public def JetState.num (w : JetState) (h : ℕ) :=
  ((w.b.mul h w.s.d).add (w.s.j.mul h w.e)).add ((w.prod h).mul h (w.prod h))

@[expose] public def JetState.first (w : JetState) (h : ℕ) :=
  H^3 * L h^4 / (4*(H*w.s.d.sq+L h^2)*(H*w.s.j.sq+L h^2))

/-- The first weight bounds the sixth power of the multiplier derivative.
The lower estimate for the numerator pays a rounding allowance of 1/1000. -/
@[expose] public def JetState.valid (w : JetState) (h t : ℕ) :=
  let s := w.first h
  w.s.good h s && decide (0 < s) && decide (s ≤ t) &&
    fits h (w.prod h) && decide ((w.num h).sq ≤ 10^16 * L h^2) &&
    decide ((t-s)*H^2*1000*L h^2 + 8*s^3*L h^2 ≤ 8000*s^3*(w.num h).sq)

@[expose] public def steps (h : ℕ) (c : G) (t : ℕ) (w : JetState) : ℕ → Bool
  | 0 => w.limits h && w.valid h t
  | m+1 => w.limits h && decide (L h^2 ≤ H*w.s.a.sq) && decide (w.s.a.sq ≤ 9*L h^2) &&
      steps h c t (w.next h c) m

@[expose] public def low (h : ℕ) (u : Seed) :=
  decide (h = 40) && decide (u.n ≤ 16) && steps h u.c u.t (baseState h u.c) u.n

end Blocks

end Candidate.Grid

end
end MandelbrotArea.Periods.RadialSum
