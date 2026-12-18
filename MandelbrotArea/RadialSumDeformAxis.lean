module

public import MandelbrotArea.RadialSumDeformDisc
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
# Uniqueness of a positive product on a scaled circle
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Deform

open Susceptibility
open Lauricella (K)
open Rotation

open Product
variable {u v : ℂ}

public lemma divided_at (s : period U = period V) (h : ‖v‖ = 1) (t : Inside a)
    (e : Positive (extended U a * conj (extended V (v*a)))) : Positive (divided U V v a) := by
  have y := ratio (point_ne V (t.turn h)) e
  have d : (if period V = 1 then a else 1) ≠ 0 := by
    split
    · exact t.1
    exact one_ne_zero
  have b := base_value U (norm_one (α:=ℂ)) t.2
  rw [one_mul,s] at b
  rw [b,base_value V h t.2,mul_div_mul_left _ _ d] at y
  exact y

public theorem distinct (s : period U = period V) (h : ‖v‖ = 1) (t : Inside a)
    (d : ¬(U = V ∧ v = 1)) :
    ∀ᶠ z in codiscreteWithin (Metric.sphere (0:ℂ) 1),
      ¬Positive (extended U (a*z) * conj (extended V (v*(a*z)))) := by
  have y := divided_holomorphic U V t h
  have x : Inside (conj a) := ⟨(map_ne_zero _).mpr t.1,by simpa using t.2⟩
  have u := divided_holomorphic (mirror U) (mirror V) x (show ‖conj v‖ = 1 by simpa using h)
  rcases alternative y u with b|b
  · filter_upwards [self_mem_codiscreteWithin _] with z e
    have m := mem_sphere_zero_iff_norm.mp e
    intro l
    obtain ⟨r,g,k⟩ := divided_at s h (t.mul (inside m)) l
    apply d
    refine rigid s h g fun w i ↦ ?_
    have e := constant_extension t (divided_analytic U V h) b i
    have f := (div_eq_iff (base_ne V h i.le)).mp (e.trans ((b _ m.le).symm.trans k))
    have j := base_value U (norm_one (α:=ℂ)) i.le
    rw [one_mul] at j
    rw [j,s,base_value V h i.le,f,mul_left_comm]
  filter_upwards [self_mem_codiscreteWithin _,b] with z e l
  have m := mem_sphere_zero_iff_norm.mp e
  have y := t.mul (inside m)
  intro g
  obtain ⟨r,_,k⟩ := divided_at s h y g
  apply l
  have f := base_conj U (norm_one (α:=ℂ)) y.2
  rw [map_one] at f
  rw [Complex.inv_eq_conj m,← map_mul,Rotation.divided,Rotation.divided,f,base_conj V h y.2,← map_div₀]
  change divided U V v (a*z) = conj (divided U V v (a*z))
  rw [k,Complex.conj_ofReal]

end TracePair.Deform

end
end MandelbrotArea.Periods.RadialSum
