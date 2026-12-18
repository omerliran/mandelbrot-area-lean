module

public import MandelbrotArea.RadialSumLogPotentialTipProduct
public import MandelbrotArea.AntipodalSimple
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
# Center differences are units modulo two
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Split

open Susceptibility
open Lauricella (K)

@[expose] public def oddUnit (a : ℂ) :=
  ∃ u v : ℂ, IsIntegral ℤ u ∧ IsIntegral ℤ v ∧ 2*u + a*v = 1

public theorem secant (h : IsIntegral ℤ a) (e : IsIntegral ℤ b) (n : ℕ) :
    ∃ t : ℂ, IsIntegral ℤ t ∧ critical n a - critical n b = (a-b)*t := by
  induction n with
  | zero => exact ⟨1,isIntegral_one,by simp [critical]⟩
  | succ n ih =>
    obtain ⟨u,v,d⟩ := ih
    refine ⟨1+(critical n a+critical n b)*u,isIntegral_one.add
      (((integral_values h n).1.add (integral_values e n).1).mul v),?_⟩
    rw [critical]
    linear_combination (critical n a + critical n b) * d

public theorem separated (h : critical n a = 0) (e : critical n b = 0) (d : a ≠ b) :
    oddUnit (a-b) := by
  cases n with
  | zero => exact (d (h.trans e.symm)).elim
  | succ n =>
    have u := center_integral h
    have v := center_integral e
    obtain ⟨t,a₀,b₀⟩ := secant u v n
    refine ⟨-(critical n b*t),-(t^2),((integral_values v n).1.mul a₀).neg,(a₀.pow _).neg,?_⟩
    apply mul_left_cancel₀ (sub_ne_zero.mpr d)
    rw [critical] at h e
    linear_combination -h + e + (critical n a+critical n b+(a-b)*t)*b₀

public lemma impossible (h : oddUnit a) (e : oddUnit b)
    (s : IsIntegral ℤ a) (r : IsIntegral ℤ b) (u : 2*a^2+3*a*b+2*b^2 = 0) : False := by
  obtain ⟨x,y,t,v,k⟩ := h
  obtain ⟨i,j,f,g,l⟩ := e
  have p : IsIntegral ℤ (2:ℂ) := by
    rw [← one_add_one_eq_two]
    exact isIntegral_one.add isIntegral_one
  apply Renorm.Transverse.no_halves
    (2*x*i+x*b*j+i*a*y-(a^2+a*b+b^2)*y*j)
    (((((p.mul t).mul f).add ((t.mul r).mul g)).add ((f.mul s).mul v)).sub
      ((((s.pow 2).add (s.mul r)).add (r.pow 2)).mul v |>.mul g))
  linear_combination (2*i+b*j)*k+l-y*j*u

end TracePair.Split

end
end MandelbrotArea.Periods.RadialSum
