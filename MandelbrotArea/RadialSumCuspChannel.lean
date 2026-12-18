module

public import MandelbrotArea.RadialSumCuspSplit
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
# Geometric expansion up to the exact circle of first contact
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Cusp

open Susceptibility Rotation Forward Transfer Deform Disk Endpoint
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s L : ℕ}

@[expose] public def reach (q : ℕ) := (level q)⁻¹

public lemma reach_pos (t : 0 < q) : 0 < reach q := inv_pos.mpr (level_pos t)

public lemma within (t : 0 < q) : ‖b‖ * reach q < 1 ↔ ‖b‖ < level q := by
  rw [reach,←div_eq_mul_inv,div_lt_one (level_pos t)]

public lemma annulus (t : q.Prime) (e : U ∈ Collar.block p) (d : V ∈ Collar.block p)
    (h : ‖v‖ = 1) (l : ‖w‖ = 1) :
    ‖factorAt (Deform.radius q^p) v U V w‖⁻¹ ≤ reach q :=
  inv_anti₀ (level_pos t.pos) (Disk.product_min t e d h l)

public lemma point_series (t : q.Prime) (e : ‖b‖*reach q < 1) (p : ℕ)
    (h : ‖v‖ = 1) (l : ‖w‖ = 1) :
    HasSum (fun m ↦ b^m * Inner.block q p (Inner.power m) v w) (Inner.block q p (Inner.cauchy b) v w) := by
  have y (U : ↑components) (a : U ∈ Collar.block p) (V : ↑components) (d : V ∈ Collar.block p) :
      HasSum (fun m ↦ b^m * Deform.pairAt (Deform.radius q^p) v U V (Inner.power m) w)
        (Deform.pairAt (Deform.radius q^p) v U V (Inner.cauchy b) w) := by
    have u := (mul_le_mul_of_nonneg_left (Cusp.annulus t a d h l) (norm_nonneg b)).trans_lt e
    rw [←div_eq_mul_inv,div_lt_one (norm_pos_iff.mpr (Inner.annulus t a d h l).1)] at u
    refine ((Exterior.geometric u).mul_left (Deform.velocity (Deform.radius q^p) v U V w)).congr_fun
      fun _ ↦ ?_
    rw [Deform.pairAt,Inner.power]
    ring
  refine (hasSum_sum (fun U a ↦ hasSum_sum (y U a))).congr_fun fun m ↦ ?_
  simp only [Inner.block,slice,Product.particle,Finset.mul_sum,Deform.pairAt,Deform.velocity,factorAt]

public theorem uniform (t : q.Prime) (p : ℕ) :
    ∃ D : ℝ, ∀ (m : ℕ) (v w : ℂ), ‖v‖ = 1 → ‖w‖ = 1 →
      ‖Inner.block q p (Inner.power m) v w‖ ≤ D * reach q^(m+1) := by
  obtain ⟨D,d⟩ := Inner.velocity_bound t p
  have := reach_pos t.pos
  refine ⟨D,fun m v w h l ↦ ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (d v w h l) (by positivity : 0 ≤ reach q^(m+1)))
  rw [Inner.block,slice,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun U a ↦ ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun V y ↦ ?_)
  rw [Product.particle,norm_mul,Inner.power,norm_pow,norm_inv]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (Cusp.annulus t a y h l) _) (norm_nonneg _)

public theorem average_series (t : 0 < q) {G : ℕ → ℂ → ℂ}
    (e : ‖b‖*reach q < 1) (c : ∀ m, ContinuousOn (G m) (Metric.sphere 0 1))
    (y : ∀ w : ℂ, ‖w‖ = 1 → HasSum (fun m ↦ b^m * G m w) (f w))
    (u : ∃ D : ℝ, ∀ (m : ℕ) (w : ℂ), ‖w‖ = 1 → ‖G m w‖ ≤ D * reach q^(m+1)) :
    HasSum (fun m ↦ b^m * circleAverage (G m) 0 1) (circleAverage f 0 1) := by
  have := reach_pos t
  obtain ⟨D,d⟩ := u
  let H := fun m w ↦ b^m * G m w
  have a := (summable_geometric_of_lt_one (by positivity) e).mul_left (D*reach q)
  have i (m : ℕ) : ContinuousOn (H m) (Metric.sphere 0 1) := continuousOn_const.mul (c m)
  have l (m : ℕ) (w : ℂ) (h : ‖w‖ = 1) : ‖H m w‖ ≤ D*reach q*(‖b‖*reach q)^m := by
    rw [show H m w = b^m * G m w from rfl,norm_mul,norm_pow]
    refine (mul_le_mul_of_nonneg_left (d m w h) (by positivity : 0 ≤ ‖b‖^m)).trans_eq ?_
    rw [mul_pow,pow_succ]
    ring
  have s : ContinuousOn f (Metric.sphere 0 1) :=
    (continuousOn_tsum i a (fun m _ h ↦ l m _ (mem_sphere_zero_iff_norm.mp h))).congr
      fun _ h ↦ (y _ (mem_sphere_zero_iff_norm.mp h)).tsum_eq.symm
  refine (Deform.integrate_series a i s y l).congr_fun fun m ↦ ?_
  rw [← smul_eq_mul,← Real.circleAverage_smul]
  rfl

public theorem circles (t : q.Prime) (e : ‖b‖*reach q < 1) (p : ℕ) (h : ‖v‖ = 1) :
    HasSum (fun m ↦ b^m * Deform.mean p (Inner.power m) (Deform.radius q^p) v)
      (Deform.mean p (Inner.cauchy b) (Deform.radius q^p) v) := by
  refine Cusp.average_series t.pos (G:=fun m ↦ Inner.block q p (Inner.power m) v) e (fun m ↦ Inner.point_cont t m p h)
    (fun _ l ↦ Cusp.point_series t e p h l) ?_
  obtain ⟨D,d⟩ := Cusp.uniform t p
  exact ⟨D,fun m w l ↦ d m v w h l⟩

public theorem rotations (t : q.Prime) (e : ‖b‖*reach q < 1) (p : ℕ) :
    HasSum (fun m ↦ b^m * Deform.baseline p (Inner.power m) (Deform.radius q^p))
      (Deform.baseline p (Inner.cauchy b) (Deform.radius q^p)) := by
  refine Cusp.average_series t.pos (G:=fun m ↦ Deform.mean p (Inner.power m) (Deform.radius q^p))
    e (fun m ↦ Inner.continuous_mean m p ((radius_inside t.pos).pow p)) (fun _ l ↦ Cusp.circles t e p l) ?_
  obtain ⟨D,d⟩ := Cusp.uniform t p
  refine ⟨D,fun m v h ↦ ?_⟩
  refine Real.norm_circleAverage_le_circleAverage_norm.trans
    (Real.circleAverage_mono_on_of_le_circle ?_ ?_)
  · exact (Inner.point_cont t m p h).norm.circleIntegrable zero_le_one
  intro w l
  exact d m v w h (by simpa using l)

public theorem kernel_series (t : q.Prime) (e : ‖b‖*reach q < 1) (p : ℕ) (l : 0 < d) :
    HasSum (fun m ↦ b^m * Deform.kernel p d (Inner.power m) (Deform.radius q^p) 1)
      (Deform.kernel p d (Inner.cauchy b) (Deform.radius q^p) 1) := by
  have y (i : ℕ) (_ : i ∈ Finset.range d) := Cusp.circles t e p (RadialSum.unit l i)
  simp only [Deform.kernel,RadialSum.average,mul_one]
  refine ((hasSum_sum y).div_const (d:ℂ)).congr_fun fun m ↦ ?_
  rw [← mul_div_assoc,Finset.mul_sum]

public theorem moment_series (t : q.Prime) (e : ‖b‖*reach q < 1) (n : ℕ) :
    HasSum (fun m ↦ b^m * Deform.moment n (Inner.power m) (Deform.radius q) 1)
      (Deform.moment n (Inner.cauchy b) (Deform.radius q) 1) := by
  have y (p : ℕ) (d : p ∈ n.divisors) := Nat.div_pos
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp d).2)
      (Nat.dvd_of_mem_divisors d)) (divisor_pos d)
  have l (p : ℕ) (d : p ∈ n.divisors) :=
    ((Cusp.kernel_series t e p (y p d)).sub (Cusp.rotations t e p)).mul_left (Rotation.coefficient p (n/p))
  simp only [Deform.moment,one_pow]
  refine (hasSum_sum l).congr_fun fun m ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_left_comm,mul_sub]

public theorem channel_series (t : q.Prime) (e : ‖b‖*reach q < 1) (n : ℕ) :
    HasSum (fun m ↦ Inner.term q b m n) (channelAt q n (Inner.cauchy b)) := by
  by_cases h : q ∣ n
  · simp only [Inner.term,channelAt,ite_eq_left h]
    exact Cusp.moment_series t e n
  simp only [Inner.term,channelAt,ite_eq_right h,mul_zero]
  exact hasSum_zero

end TracePair.Cusp

end
end MandelbrotArea.Periods.RadialSum
