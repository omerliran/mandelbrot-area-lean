module

public import MandelbrotArea.RadialSumCutSieve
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
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Restriction of all prime tests to the actual annulus of products
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Cut

open Susceptibility Rotation Deform
open Real (circleAverage)
open Product (axis Positive particle)
variable {u v : ℂ} {r s M : ℝ}

public lemma mean_congr (t : q.Prime)
    (l : ∀ z : ℂ, Disk.floorRadius q ^ 2 ≤ ‖z‖ → ‖z‖ ≤ 4 → f z = c * g z)
    (p : ℕ) (h : ‖v‖ = 1) :
    Deform.mean p f (Deform.radius q ^ p) v =
      c * Deform.mean p g (Deform.radius q ^ p) v := by
  rw [Deform.mean,Deform.mean,←smul_eq_mul,←Real.circleAverage_fun_smul]
  apply Real.circleAverage_congr_sphere
  rw [abs_one]
  intro w e
  have a := mem_sphere_zero_iff_norm.mp e
  dsimp only [slice,smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun U u ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun V d ↦ ?_
  change Deform.pairAt (Deform.radius q ^ p) v U V f w =
    c * Deform.pairAt (Deform.radius q ^ p) v U V g w
  rw [Deform.pairAt,Deform.pairAt,l _ (Disk.product_min t u d h a)
    (pair_bound ((radius_inside t.pos).pow p) h U V a),mul_left_comm]

public theorem test_congr (t : q.Prime)
    (l : ∀ z : ℂ, Disk.floorRadius q ^ 2 ≤ ‖z‖ → ‖z‖ ≤ 4 → f z = c * g z) :
    Deform.test q f = c * Deform.test q g := by
  rw [Deform.test,Deform.test,mul_left_comm c]
  congr 1
  rw [←tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [channelAt,channelAt]
  split
  · rw [Deform.moment,Deform.moment,Finset.mul_sum]
    refine Finset.sum_congr rfl fun p e ↦ ?_
    have b := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp e).2)
      (Nat.dvd_of_mem_divisors e)) (divisor_pos e)
    rw [one_pow,mul_left_comm c,mul_sub c]
    congr 2
    · rw [Deform.kernel,Deform.kernel,RadialSum.average,RadialSum.average,
        ←mul_div_assoc,Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_one,mean_congr t l p (unit b i)]
    rw [Deform.baseline,Deform.baseline,←smul_eq_mul,←Real.circleAverage_fun_smul]
    apply Real.circleAverage_congr_sphere
    rw [abs_one]
    exact fun _ y ↦ mean_congr t l p (mem_sphere_zero_iff_norm.mp y)
  rw [mul_zero]

public theorem signal_end (t : q.Prime) (h : 2 ≤ r) :
    Jump.signal q (kernelLog r) = Jump.signal q Jump.logarithm := by
  have y : 0 ≤ r := by linarith
  apply Complex.ofReal_injective
  rw [Jump.signal_eq (jump y) t,Jump.signal_eq Jump.probe t]
  refine (test_congr (c:=1) (g:=axis) t ?_).trans (one_mul _)
  intro z _ l
  rw [one_mul]
  by_cases d : Positive z
  · obtain ⟨x,a,rfl⟩ := d
    rw [Complex.norm_real,Real.norm_of_nonneg a.le] at l
    rw [ordinary a (by nlinarith) y,axis,ite_eq_left (show Positive (x:ℂ) from ⟨_,a,rfl⟩)]
  rw [mark,axis,ite_eq_right d,zero_mul]

public theorem signal_start (t : q.Prime) (h : 0 ≤ r) (b : r ≤ Disk.floorRadius q) :
    Jump.signal q (kernelLog r) = -2 * π * r^2 := by
  have l : ∀ z : ℂ, Disk.floorRadius q ^ 2 ≤ ‖z‖ → ‖z‖ ≤ 4 →
      mark r z = (r:ℂ)^2 * Jump.marked z := by
    intro z d _
    have y := Real.sqrt_le_sqrt d
    rw [Real.sqrt_sq (Disk.floor_pos t.pos).le] at y
    rw [mark,clip,min_eq_left (b.trans y),Jump.marked,mul_left_comm]
  apply Complex.ofReal_injective
  rw [Jump.signal_eq (jump h) t,test_congr t l,Jump.exact_jump t]
  push_cast
  ring

end TracePair.Cut

end
end MandelbrotArea.Periods.RadialSum
