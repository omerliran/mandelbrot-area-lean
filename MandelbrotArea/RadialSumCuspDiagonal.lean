module

public import MandelbrotArea.RadialSumCuspResidue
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
# Comparison with the principal diagonal kernel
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

@[expose] public def baseKernel (q : ℕ) (F : ℂ → ℂ) :=
  Deform.kernel 1 1 F (Deform.radius q) 1

@[expose] public def simple (q m : ℕ) := ∑ j ∈ Finset.range (m+1), energy q j m

@[expose] public def difference (q m : ℕ) :=
  (level q:ℂ)^m * baseKernel q (Inner.power m) - (π:ℂ)*simple q m

public lemma simple_eq (t : 0 < q) (u : 0 < m) :
    (level q:ℂ)^m * Rotation.scale (m-1) *
      Deform.polar (m-1) 1 1 (scaleAt q) = (π:ℂ)*simple q m := by
  rw [polar_eq t u]
  simp [simple,Finset.mul_sum]

public lemma base_eq (t : 0 < q) (u : 0 < m) :
    difference q m = (level q:ℂ)^m *
      (Deform.moment 1 (inverseMoment (m-1)) (Deform.radius q) 1 -
       Deform.boundary (m-1) 1 (scaleAt q)) := by
  have y : Inner.power m = inverseMoment (m-1) := by
    funext z
    rw [Inner.power,inverseMoment,show m-1+2=m+1 by omega]
  have a : Rotation.coefficient 1 1 = 1 := by
    simp [Rotation.coefficient,Rotation.weight_one,Rotation.unitary,mu]
  rw [difference,←simple_eq t u,y,baseKernel]
  simp [Deform.moment,Deform.boundary,a,inverse_base _ _ (radius_inside t),mul_sub,mul_assoc]

@[expose] public def tailConstant (q : ℕ) := ∑' k : ℕ, (k:ℝ)^1 * ‖scaleAt q‖^k

public lemma difference_bound (t : q.Prime) (u : 0 < m) :
    ‖difference q m‖ ≤ (225*π*tailConstant q) * ((m:ℝ)^4 * (16*level q)^m) := by
  have a := group_sum (m-1) 1 (radius_inside t.pos) norm_one
  have e : ‖‖scaleAt q‖‖ < 1 := by
    rw [norm_norm,scaleAt,argument_norm _ norm_one]
    exact pow_lt_one₀ (norm_nonneg _) (Inner.radius_strict t) (by decide)
  have b := (summable_pow_mul_geometric_of_norm_lt_one 1 e).hasSum.mul_right (Disk.cost (m-1) 1)
  have := level_pos t.pos
  rw [base_eq t.pos u,scaleAt,←a.tsum_eq,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg (level_pos t.pos).le]
  refine (mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm a.summable.norm).trans
    (a.summable.norm.tsum_le_tsum (fun k ↦ ?_) b.summable))
    (by positivity : 0 ≤ level q^m)).trans_eq ?_
  · rcases Nat.eq_zero_or_pos k with y|v
    · simp [y]
    rw [norm_mul,norm_mul (_ ^ _ * (k:ℂ)),norm_mul (_ ^ _),Complex.norm_natCast,
      Rotation.weight_one,Complex.ofReal_one,one_mul,one_mul,norm_pow,pow_one,
      Disk.cost,mul_left_comm,mul_comm (‖_‖^k)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (Inner.scale_bound _)
      (combined_bound _ _ v) (norm_nonneg _) Real.pi_pos.le) (by positivity)
  rw [b.tsum_eq,Disk.cost,Nat.sub_add_cancel u,Nat.cast_one,mul_pow,tailConstant]
  ring

public lemma diff_sum (t : q.Prime) : Summable (difference q) := by
  have a := level_pos t.pos
  have h : ‖16*level q‖ < 1 := by rw [Real.norm_of_nonneg (by positivity)];exact level_small t
  have b := (summable_pow_mul_geometric_of_norm_lt_one 4 h).mul_left (225*π*tailConstant q)
  rw [←summable_nat_add_iff 1] at b ⊢
  exact Summable.of_norm_bounded b fun m ↦ difference_bound t (Nat.succ_pos m)

end TracePair.Cusp

end
end MandelbrotArea.Periods.RadialSum
