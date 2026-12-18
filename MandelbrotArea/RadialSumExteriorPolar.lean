module

public import MandelbrotArea.RadialSumExteriorMetric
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
# Exact circle means of the polar parts of all fixed-period power traces
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Exterior

open Susceptibility
open Lauricella (K)

open Real (circleAverage)
open Means

public lemma polar_cont (l : ‖a‖ < r) (n : ℕ) (f : ℂ → ℂ) :
    ContinuousOn (fun w ↦ polar n f (r*w-a)) (Metric.sphere 0 1) := by
  intro w h
  have y := mem_sphere_zero_iff_norm.mp h
  have u : 0 < r := (norm_nonneg _).trans_lt l
  have v : (r:ℂ)*w-a ≠ 0 := sub_ne_zero.mpr fun t ↦ by
    apply l.ne
    rw [← t,norm_mul,y,mul_one,Complex.norm_real,Real.norm_of_nonneg u.le]
  exact ((polar_analytic n f v).continuousAt.comp (f:=fun z : ℂ ↦ r*z-a) (x:=w)
    ((continuousAt_const.mul continuousAt_id).sub continuousAt_const)).continuousWithinAt

public lemma inverse_avg (l : ‖a‖ < r) (n : ℕ) (z : ℂ) :
    circleAverage (fun w ↦ z/(r*w-a)^(n+1)) 0 1 = 0 := by
  have u : 0 < r := (norm_nonneg _).trans_lt l
  let G := fun w : ℂ ↦ z * (w/(r-a*w))^(n+1)
  have v : AnalyticOnNhd ℂ G (closedBall 0 1) := by
    intro w h
    have t : (r:ℂ)-a*w ≠ 0 := sub_ne_zero.mpr fun d ↦ by
      have b : ‖a*w‖ ≤ ‖a‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp h)
      rw [← d,Complex.norm_real,Real.norm_of_nonneg u.le] at b
      exact l.not_ge b
    exact analyticAt_const.mul ((analyticAt_id.div
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) t).pow _)
  have e : circleAverage G 0 1 = G 0 := by
    apply DiffContOnCl.circleAverage
    rw [abs_one]; exact v.differentiableOn.diffContOnCl_ball Subset.rfl
  rw [← Real.circleAverage_zero_one_congr_inv]
  refine (Real.circleAverage_congr_sphere (f₂:=G) ?_).trans (e.trans (by simp [G]))
  intro w h
  have j : ‖w‖ = 1 := by simpa using h
  have b : w ≠ 0 := by rintro rfl; simp at j
  change z/(r*w⁻¹-a)^(n+1) = z * (w/(r-a*w))^(n+1)
  rw [show (r:ℂ)*w⁻¹-a = (r-a*w)/w by field_simp,div_eq_mul_inv z,
    ← inv_pow,inv_div]

public theorem polar_avg (l : ‖a‖ < r) (n : ℕ) (f : ℂ → ℂ) :
    circleAverage (fun w ↦ polar n f (r*w-a)) 0 1 = 0 := by
  induction n generalizing f with
  | zero => simp [polar,Real.circleAverage_const]
  | succ n ih =>
    have A : ContinuousOn (fun w ↦ f 0 / (r*w-a)^(n+1)) (Metric.sphere 0 1) := by
      have u := (polar_cont l (n+1) f).sub (polar_cont l n (dslope f 0))
      refine u.congr fun w _ ↦ ?_
      simp [polar]
    simp only [polar]
    rw [Real.circleAverage_fun_add (A.circleIntegrable zero_le_one)
      ((polar_cont l _ _).circleIntegrable zero_le_one),inverse_avg l,ih,zero_add]

public lemma single_eq (n m : ℕ) (d : c ≠ a) :
    tested n a (fun z ↦ z^m * (c-z)⁻¹) =
      polar (n+1) (fun z ↦ numerator (n+1) a z * (a+z)^m) (c-a) := by
  have h : AnalyticAt ℂ (fun z ↦ numerator (n+1) a z * (a+z)^m) 0 :=
    (numerator_analytic _ _).fun_mul ((analyticAt_const.fun_add analyticAt_id).fun_pow m)
  rw [polar_coeff h (sub_ne_zero.mpr d),tested]
  simp only [mul_assoc,sub_add_eq_sub_sub]

public lemma location (a : ↑centers) : ‖a.val‖ ≤ 2 :=
  critical_bound (component_sub _ (center_mem a)) 0

public lemma outer (b : 2 < r) (a : ↑centers) (l : ‖w‖ = 1) : (r:ℂ)*w ≠ a.val := by
  intro e
  have h := location a
  rw [← e,norm_mul,l,mul_one,Complex.norm_real,Real.norm_of_nonneg (by linarith)] at h
  exact b.not_ge h

public theorem mixed_cont (b : 2 < r) (n p m : ℕ) :
    ContinuousOn (fun w ↦ mixed n p m (r*w)) (Metric.sphere 0 1) := by
  unfold mixed
  refine continuousOn_finsetSum _ fun a _ ↦ ?_
  refine (polar_cont ((location a).trans_lt b) (n+1)
    (fun z ↦ numerator (n+1) a.val z * (a.val+z)^m)).congr fun w l ↦ ?_
  exact single_eq _ _ (outer b a (mem_sphere_zero_iff_norm.mp l))

public theorem mixed_average (b : 2 < r) (n p m : ℕ) :
    circleAverage (fun w ↦ mixed n p m (r*w)) 0 1 = 0 := by
  let F := fun (a : ↑centers) (w : ℂ) ↦
    polar (n+1) (fun z ↦ numerator (n+1) a.val z * (a.val+z)^m) (r*w-a.val)
  have c (a : ↑centers) (_ : a ∈ exactCenters p) : CircleIntegrable (F a) 0 1 :=
    (polar_cont ((location a).trans_lt b) _ _).circleIntegrable zero_le_one
  refine (Real.circleAverage_congr_sphere
    (f₂:=fun w ↦ ∑ a ∈ exactCenters p, F a w) ?_).trans ?_
  · intro w h
    exact Finset.sum_congr rfl fun a _ ↦ single_eq _ _ (outer b a (by simpa using h))
  rw [Real.circleAverage_fun_sum c]
  exact Finset.sum_eq_zero fun a _ ↦ polar_avg ((location a).trans_lt b) _ _

public lemma mixed_step (n p m : ℕ) (h : ∀ a : ↑centers, c ≠ a.val) :
    c * mixed n p m c = row n p m + mixed n p (m+1) c := by
  rw [mixed,mixed,Means.row,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ single_next _ _ (h a)

public theorem coefficient (b : 2 < r) (n p m j : ℕ) :
    circleAverage (fun w ↦ (r*w)^(j+1) * mixed n p m (r*w)) 0 1 = Means.row n p (m+j) := by
  induction j generalizing m with
  | zero =>
    have a := mixed_cont b n p (m+1)
    have y := (continuousOn_const (c:=Means.row n p m)
      (s:=Metric.sphere (0:ℂ) 1)).circleIntegrable zero_le_one
    refine (Real.circleAverage_congr_sphere
      (f₂:=fun w ↦ Means.row n p m + mixed n p (m+1) (r*w)) ?_).trans ?_
    · intro w l
      simp only [zero_add,pow_one]
      exact mixed_step _ _ _ (fun a ↦ outer b a (by simpa using l))
    rw [Real.circleAverage_fun_add y (a.circleIntegrable zero_le_one),
      Real.circleAverage_const,mixed_average b,add_zero,Nat.add_zero]
  | succ j ih =>
    let A := (r:ℂ)^(j+1) * Means.row n p m
    have a : Continuous (fun w : ℂ ↦ A * w^(j+1)) := by fun_prop
    have y : ContinuousOn (fun w ↦ (r*w)^(j+1) * mixed n p (m+1) (r*w))
        (Metric.sphere 0 1) :=
      (show Continuous (fun w : ℂ ↦ ((r:ℂ)*w)^(j+1)) by fun_prop).continuousOn.mul
        (mixed_cont b _ _ _)
    refine (Real.circleAverage_congr_sphere (f₂:=fun w ↦
      A * w^(j+1) + (r*w)^(j+1) * mixed n p (m+1) (r*w)) ?_).trans ?_
    · intro w l
      dsimp only
      rw [pow_succ ((r:ℂ)*w) (j+1),mul_assoc,
        mixed_step _ _ _ (fun a ↦ outer b a (by simpa using l)),mul_add,mul_pow]
      unfold A
      ring
    rw [Real.circleAverage_fun_add (a.continuousOn.circleIntegrable zero_le_one)
      (y.circleIntegrable zero_le_one),Moving.average_exp,ite_eq_right (Nat.succ_ne_zero j),
      zero_add,ih,show m+1+j = m+(j+1) by omega]

end TracePair.Exterior

end
end MandelbrotArea.Periods.RadialSum
