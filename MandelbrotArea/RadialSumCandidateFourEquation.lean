module

public import MandelbrotArea.RadialSumCandidateOddProfile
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
# The period-four layer as a subset of a sextic region
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Four

@[expose] public def eqn (c z : ℂ) :=
  c^6+3*c^5+3*c^4+3*c^3+2*c^2+1 +
    z*(c^4+c^3-c^2-3)/16 + z^2*(3-c^2)/256 - z^3/4096

private lemma eliminate {s : ℂ} (h : s^3+(4*c+3)*s+4=0) :
    eqn c (16*(c^2+c+1)+8*c*(s^2+s)) = 0 := by
  unfold eqn
  linear_combination -c^3/8*(s^3+3*s^2+(4*c+6)*s+4*c)*h

private lemma pair {A B : ℂ} (e : A*B = -1)
    (u : A^2*(2*B-A^2-4*c) = 2*A-B^2-4*c) :
    eqn c (4*(A^2+2*c-B)*(B^2+2*c-A)) = 0 := by
  have h : (A+B)^3+(4*c+3)*(A+B)+4=0 := by
    linear_combination B*u + (A^3+4*c*A+3*(A+B)+4-2*A*B)*e
  have v : 4*(A^2+2*c-B)*(B^2+2*c-A) =
      16*(c^2+c+1)+8*c*((A+B)^2+(A+B)) := by
    linear_combination 4*(A*B+3*(A+B)-4*c)*e - 4*h
  rw [v]
  exact eliminate h

public theorem cycle {x y u v : ℂ}
    (a : x^2+c=y) (b : y^2+c=u) (d : u^2+c=v) (e : v^2+c=x) (t : x ≠ u) :
    eqn c (2*v*(2*u*(2*y*(2*x)))) = 0 := by
  have s : (x-u)*(x+u) = y-v := by linear_combination a-d
  have l : (y-v)*(y+v) = u-x := by linear_combination b-e
  have z : (x+u)*(y+v) = -1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr t)
    linear_combination (y+v)*s+l
  have p : 2*(y+v)-(x+u)^2-4*c = (x-u)^2 := by linear_combination -2*a-2*d
  have q : 2*(x+u)-(y+v)^2-4*c = (y-v)^2 := by linear_combination -2*b-2*e
  have r : (x+u)^2*(2*(y+v)-(x+u)^2-4*c) = 2*(x+u)-(y+v)^2-4*c := by
    rw [p,q,mul_comm,← mul_pow,s]
  have k : 2*v*(2*u*(2*y*(2*x))) =
      4*((x+u)^2+2*c-(y+v))*((y+v)^2+2*c-(x+u)) := by
    rw [show (x+u)^2+2*c-(y+v)=2*x*u by linear_combination a+d,
      show (y+v)^2+2*c-(x+u)=2*y*v by linear_combination b+e]
    ring
  rw [k]
  exact pair z r

public theorem equation (h : c ∈ layer 4) : ∃ z : ℂ, ‖z‖ ≤ 1 ∧ eqn c z = 0 := by
  obtain ⟨x,hx,hz⟩ := h.1
  let y := x^2+c
  let u := y^2+c
  let v := u^2+c
  change v^2+c=x at hx
  change ‖2*v*(2*u*(2*y*(2*x*1)))‖ < 1 at hz
  rw [mul_one] at hz
  have n : x ≠ u := by
    intro e
    have s : v=y := by unfold v; rw [← e]
    rw [s,← e] at hz
    have g : c ∈ test 2 := by
      refine ⟨x,e.symm,?_⟩
      change ‖2*y*(2*x*1)‖ < 1
      rw [mul_one]
      rw [show 2*y*(2*x*(2*y*(2*x))) = (2*y*(2*x))^2 by ring,norm_pow] at hz
      nlinarith
    exact h.2 (mem_iUnion.mpr ⟨2,mem_iUnion.mpr ⟨by decide,g⟩⟩)
  exact ⟨_,hz.le,cycle (x:=x) (u:=u) (y:=y) (v:=v) rfl rfl rfl hx n⟩

end Candidate.Four

end
end MandelbrotArea.Periods.RadialSum
