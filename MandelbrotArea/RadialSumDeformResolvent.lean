module

public import MandelbrotArea.RadialSumDeformTail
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
# The moving rational test as a convergent sum on every pair of component charts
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

open Real (circleAverage)
open Product (particle)
variable {v : ℂ}

@[expose] public def speed (q : ℕ) (z : ℂ) := z/(q:ℂ)^2

@[expose] public def resolvent (q : ℕ) (z x : ℂ) := x^(q-1)/(1-speed q z * x)

public lemma speed_bound (h : Wide q z) : ‖speed q z‖ * 4 < 1 := by
  rw [speed,norm_div,norm_pow,Complex.norm_natCast]
  exact wide_small h

public lemma test_series (t : Wide q z) (h : ‖w‖ ≤ 4) :
    HasSum (fun m : ℕ ↦ speed q z ^ m * w^(q+m-1)) (resolvent q z w) := by
  have l : ‖speed q z * w‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_lt (speed_bound t)
  rw [resolvent,div_eq_mul_inv]
  refine ((hasSum_geometric_of_norm_lt_one l).mul_left _).congr_fun fun m ↦ ?_
  rw [show q+m-1=q-1+m by have := t.1; omega,pow_add,mul_pow]
  ring

public lemma regular (h : Wide q z) (u : ‖w‖ ≤ 4) : ContinuousAt (resolvent q z) w := by
  have y := (mul_le_mul_of_nonneg_left u (norm_nonneg (speed q z))).trans_lt (speed_bound h)
  have d : 1-speed q z * w ≠ 0 := by
    apply sub_ne_zero.mpr
    intro e
    rw [← norm_mul,← e,norm_one] at y
    exact y.false
  exact (continuousAt_id.pow _).div (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) d

@[expose] public def factorAt (a v : ℂ) (U V : ↑components) (w : ℂ) :=
  extended U (a*w) * conj (extended V (v*(a*w)))

@[expose] public def velocity (a v : ℂ) (U V : ↑components) (w : ℂ) :=
  (π:ℂ)*(a*w)*deriv (extended U) (a*w)*conj (extended V (v*(a*w)))

@[expose] public def pairAt (a v : ℂ) (U V : ↑components) (F : ℂ → ℂ) (w : ℂ) :=
  velocity a v U V w * F (factorAt a v U V w)

public lemma pair_bound (b : Inside a) (h : ‖v‖ = 1) (U V : ↑components) (l : ‖w‖ = 1) :
    ‖factorAt a v U V w‖ ≤ 4 := by
  have t := b.mul (inside l)
  rw [factorAt,norm_mul,Complex.norm_conj]
  exact (mul_le_mul (Exterior.chart_bound U t.2) (Exterior.chart_bound V (t.turn h).2)
    (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)

public lemma pair_cont (b : Inside a) (h : ‖v‖ = 1) (U V : ↑components) (l : ‖w‖ = 1) :
    ContinuousAt (factorAt a v U V) w ∧ ContinuousAt (velocity a v U V) w := by
  have t := b.mul (inside l)
  have i : ContinuousAt (fun w : ℂ ↦ a*w) w := continuousAt_const.mul continuousAt_id
  have e := at_circle U t.2
  have u : ContinuousAt (fun w : ℂ ↦ v*(a*w)) w := continuousAt_const.mul i
  have y := Complex.continuous_conj.continuousAt.comp
    ((at_circle V (t.turn h).2).continuousAt.comp (f:=fun w ↦ v*(a*w)) (x:=w) u)
  exact ⟨(e.continuousAt.comp i).mul y,
    ((continuousAt_const.mul i).mul (e.deriv.continuousAt.comp i)).mul y⟩

public lemma pair_integrable (b : Inside a) (h : ‖v‖ = 1) (U V : ↑components)
    (d : ∀ w : ℂ, ‖w‖ ≤ 4 → ContinuousAt f w) : ContinuousOn (pairAt a v U V f) (Metric.sphere 0 1) := by
  intro w e
  have l := mem_sphere_zero_iff_norm.mp e
  obtain ⟨y,u⟩ := pair_cont b h U V l
  exact (u.mul ((d _ (pair_bound b h U V l)).comp y)).continuousWithinAt

public theorem pair_series (t : Wide q z) (b : Inside a) (h : ‖v‖ = 1) (U V : ↑components) :
    HasSum (fun m : ℕ ↦ speed q z^m *
      circleAverage (pairAt a v U V (·^(q+m-1))) 0 1)
      (circleAverage (pairAt a v U V (resolvent q z)) 0 1) := by
  have c : ContinuousOn (velocity a v U V) (Metric.sphere 0 1) := fun _ e ↦
    (pair_cont b h U V (mem_sphere_zero_iff_norm.mp e)).2.continuousWithinAt
  obtain ⟨D,e⟩ := (isCompact_sphere (0:ℂ) 1).exists_bound_of_continuousOn c
  let F := fun (m : ℕ) w ↦ speed q z^m * pairAt a v U V (·^(q+m-1)) w
  have y := (summable_geometric_of_lt_one
    (by positivity : 0 ≤ ‖speed q z‖ * 4) (speed_bound t)).mul_left (D*4^(q-1))
  have d (m : ℕ) : ContinuousOn (F m) (Metric.sphere 0 1) :=
    continuousOn_const.mul (pair_integrable b h U V (fun _ _ ↦ continuousAt_id.pow _))
  have w (l : ℂ) (u : ‖l‖ = 1) : HasSum (fun m ↦ F m l) (pairAt a v U V (resolvent q z) l) := by
    refine ((test_series t (pair_bound b h U V u)).mul_left (velocity a v U V l)).congr_fun
      fun m ↦ ?_
    rw [mul_left_comm]
    rfl
  have g (m : ℕ) (l : ℂ) (u : ‖l‖ = 1) : ‖F m l‖ ≤ D*4^(q-1)*(‖speed q z‖*4)^m := by
    have s := e l (mem_sphere_zero_iff_norm.mpr u)
    have d := pow_le_pow_left₀ (norm_nonneg _) (pair_bound b h U V u) (q+m-1)
    have i := mul_le_mul s d (by positivity) ((norm_nonneg _).trans s)
    dsimp only [F,pairAt]
    rw [norm_mul,norm_pow,norm_mul,norm_pow]
    refine (mul_le_mul_of_nonneg_left i (by positivity : 0 ≤ ‖speed q z‖^m)).trans_eq ?_
    rw [show q+m-1=q-1+m by have := t.1; omega,pow_add,mul_pow]
    ring
  refine (integrate_series y d (pair_integrable b h U V (fun _ e ↦ regular t e)) w g).congr_fun
    fun m ↦ ?_
  rw [← smul_eq_mul,← Real.circleAverage_smul]
  rfl

public lemma mean_eq (p : ℕ) (b : Inside a) (h : ‖v‖ = 1)
    (d : ∀ w : ℂ, ‖w‖ ≤ 4 → ContinuousAt f w) :
    mean p f a v = ∑ U ∈ Collar.block p, ∑ V ∈ Collar.block p,
      circleAverage (pairAt a v U V f) 0 1 := by
  have i (U V : ↑components) := pair_integrable b h U V d
  have u (U : ↑components) (_ : U ∈ Collar.block p) :=
    (continuousOn_finsetSum (Collar.block p) (fun V _ ↦ i U V)).circleIntegrable zero_le_one
  change circleAverage (fun w ↦ ∑ U ∈ Collar.block p, ∑ V ∈ Collar.block p,
    pairAt a v U V f w) 0 1 = _
  rw [Real.circleAverage_fun_sum u]
  exact Finset.sum_congr rfl fun U _ ↦ Real.circleAverage_fun_sum
    (fun V _ ↦ (i U V).circleIntegrable zero_le_one)

public theorem mean_geometric (t : Wide q z) (p : ℕ) (b : Inside a) (h : ‖v‖ = 1) :
    HasSum (fun m : ℕ ↦ speed q z^m * mean p (·^(q+m-1)) a v)
      (mean p (resolvent q z) a v) := by
  rw [mean_eq p b h (fun _ e ↦ regular t e)]
  refine (hasSum_sum (fun U _ ↦ hasSum_sum (fun V _ ↦ pair_series t b h U V))).congr_fun
    fun m ↦ ?_
  rw [mean_eq (f:=fun x ↦ x^(q+m-1)) p b h (fun _ _ ↦ continuousAt_id.pow _),Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _

end TracePair.Deform

end
end MandelbrotArea.Periods.RadialSum
