module

public import MandelbrotArea.RadialSumCuspChannel
public import MandelbrotArea.RadialSumCuspObstruction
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
# The sharp Taylor convergence threshold for the actual transform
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

public theorem absolutely (t : q.Prime) (e : ‖b‖ < level q) :
    Summable (uncurry (Inner.term q b)) := by
  have a := level_pos t.pos
  apply Summable.of_norm
  rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
  have h (m n : ℕ) : ‖uncurry (Inner.term q b) (m,n)‖ =
      (‖b‖/level q)^m * ‖Cusp.atom q m n‖ := by
    rw [uncurry_apply_pair,Inner.term,norm_mul,norm_pow,Cusp.atom,norm_mul,norm_pow,
      Complex.norm_real,Real.norm_of_nonneg a.le,div_pow]
    field_simp
  constructor
  · intro m
    exact (summable_of_ne_finset_zero (s:=Finset.range (m^2+1)) fun n u ↦ by
      rw [h,atom_cut t (Nat.lt_of_succ_le (Nat.not_lt.mp (mt Finset.mem_range.mpr u))),
        norm_zero,mul_zero])
  simp only [h,tsum_mul_left]
  have i : ‖‖b‖/level q‖ < 1 := by rw [Real.norm_of_nonneg (by positivity),div_lt_one a]; exact e
  have v := (summable_pow_mul_geometric_of_norm_lt_one 10 i).mul_left (904*π)
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity)
    (tsum_nonneg fun _ ↦ norm_nonneg _)) (fun m ↦ ?_) v
  exact (mul_le_mul_of_nonneg_left (atom_sum t m) (by positivity)).trans_eq (by ring)

public theorem series (t : q.Prime) (e : ‖b‖ < level q) :
    HasSum (fun m ↦ b^m * Deform.test q (Inner.power m)) (-Deform.transform q b) := by
  have y : -Deform.transform q b = Deform.test q (Inner.cauchy b) := by
    rw [Deform.transform,show Inner.cauchy b = fun x ↦ (-1:ℂ)*(b-x)⁻¹ by
      funext x;rw [Inner.cauchy,← neg_sub b x,inv_neg,neg_one_mul],scalar_test,neg_one_mul]
  rw [y]
  have v := absolutely t e
  have i := v.tsum_comm
  simp_rw [fun n ↦ (Cusp.channel_series t ((within t.pos).mpr e) n).tsum_eq] at i
  have l : HasSum (fun m ↦ ∑' n, Inner.term q b m n)
      (∑' n, channelAt q n (Inner.cauchy b)) := v.prod.hasSum_iff.mpr i.symm
  refine (l.mul_left (30/(π:ℂ)^2 * (q:ℂ)^2)).congr_fun fun m ↦ ?_
  simp only [Deform.test,Inner.term,tsum_mul_left]
  ring

public theorem summable_iff (t : q.Prime) (b : ℂ) :
    Summable (fun m ↦ b^m * Deform.test q (Inner.power m)) ↔ ‖b‖ < level q := by
  refine ⟨fun h ↦ ?_,fun e ↦ (series t e).summable⟩
  by_contra! e
  apply critical t
  refine Summable.of_norm_bounded h.norm fun m ↦ ?_
  rw [norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg (level_pos t.pos).le]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (level_pos t.pos).le e m) (norm_nonneg _)

end TracePair.Cusp

end
end MandelbrotArea.Periods.RadialSum
