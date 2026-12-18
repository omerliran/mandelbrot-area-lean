module

public import MandelbrotArea.RadialSumEndPath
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
public import Mathlib.Analysis.Complex.SqrtDeriv

/-!
# The boundary differential in Laurent coordinates
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Endpoint

open Susceptibility Rotation
open Real (circleAverage)
open Complex (I)
variable {u v : ℂ} {r s : ℕ}

variable {θ : ℝ}

@[expose] public def speed (θ : ℝ) := half θ * path θ / (2*root (unit θ))
@[expose] public def rate (θ : ℝ) := (unit θ / (2*root (unit θ))) * I

public lemma unit_deriv (θ : ℝ) : HasDerivAt unit (unit θ * I) θ :=
  hasDerivAt_circleMap 0 1 θ

public lemma half_deriv (θ : ℝ) : HasDerivAt half (half θ*I/2) θ := by
  refine ((unit_deriv (θ/2)).scomp θ (h:=fun s : ℝ ↦ s/2)
    ((hasDerivAt_id' θ).div_const 2)).congr_deriv ?_
  rw [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,half]
  ring

public lemma path_deriv (e : θ ∈ Ioo 0 (2*π)) : HasDerivAt path (speed θ) θ := by
  have r := root_deriv (unit_norm θ).le (unit_regular e)
  refine ((r.comp θ (h:=unit) (unit_deriv θ)).fun_neg.fun_add
    ((half_deriv θ).const_mul I)).congr_deriv ?_
  have h := root_ne (unit_regular e)
  rw [speed,path]
  field_simp
  linear_combination (half θ*root (unit θ)) * Complex.I_sq - I * half_sq θ

public lemma W_rate (e : θ ∈ Ioo 0 (2*π)) :
    HasDerivAt (fun θ ↦ W (unit θ)) (rate θ) θ := by
  have r := W_deriv (unit_norm θ).le (unit_regular e)
  refine (r.comp θ (h:=unit) (unit_deriv θ)).congr_deriv ?_
  rw [rate]
  ring

public lemma rate_speed (e : θ ∈ Ioo 0 (2*π)) :
    rate θ = (path θ ^ 2-1)/(2*path θ ^ 2)*speed θ := by
  have h := path_ne (Ioo_subset_Icc_self e)
  rw [rate,speed,quadratic,← half_sq θ]
  field_simp

public lemma path_quotient (t : 0 < q) (e : θ ∈ Ioo 0 (2*π)) :
    (1-path θ)^(q+1)*(1+path θ)^(3*q-1) / path θ^(q+1) * speed θ / 4^q =
      -rate θ * W (unit θ) ^ (q-1) * (conj ((W (unit θ))⁻¹))^q := by
  have h := Ioo_subset_Icc_self e
  rw [rate_speed e,W_conj e,W_path h]
  linear_combination -speed θ * quotient t (path_ne h)

@[expose] public def arc (q : ℕ) (θ : ℝ) :=
  (primitive q (path θ)/4^q + W (unit θ)^q/(q:ℂ))/I

public lemma arc_deriv (t : 0 < q) (e : θ ∈ Ioo 0 (2*π)) :
    HasDerivAt (arc q) (G q (unit θ)) θ := by
  have h := primitive_deriv t (regular_path (Ioo_subset_Icc_self e))
  refine ((((h.comp θ (h:=path) (path_deriv e)).div_const (4^q)).fun_add
    (((W_rate e).fun_pow q).div_const (q:ℂ))).div_const I).congr_deriv ?_
  rw [path_quotient t e,G,map_sub,map_pow,map_one,rate]
  have a : (q:ℂ) ≠ 0 := by exact_mod_cast t.ne'
  have y := Complex.I_ne_zero
  field_simp
  ring

public lemma path_cont (θ : ℝ) : ContinuousAt path θ := by
  have h := (root_cont (unit_norm θ).le).comp (f:=unit) (unit_deriv θ).continuousAt
  exact h.neg.add (continuousAt_const.mul (half_deriv θ).continuousAt)

public lemma arc_cont (t : 0 < q) : ContinuousOn (arc q) (Icc 0 (2*π)) := by
  intro θ e
  have p := (primitive_deriv t (regular_path e)).continuousAt.comp (f:=path) (path_cont θ)
  have w : ContinuousAt W (unit θ) := continuousAt_const.sub (root_cont (unit_norm θ).le)
  exact (((p.div_const (4^q)).add (((w.comp (f:=unit) (unit_deriv θ).continuousAt).pow q).div_const
    (q:ℂ))).div_const I).continuousWithinAt

end TracePair.Endpoint

end
end MandelbrotArea.Periods.RadialSum
