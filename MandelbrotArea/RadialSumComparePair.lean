module

public import MandelbrotArea.RadialSumCompareCost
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
# The dominant pair at every fixed multiple of the gap width
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Compare

open Susceptibility Rotation Forward Transfer Deform Disk
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s L : ℕ}

public lemma first_channel (t : Frame q r) :
    Forward.channel (q+r-1) q 1 1 = -(Band.fixed q r:ℂ) := by
  simp [Forward.channel,mu,ArithmeticFunction.moebius_apply_prime t.prime,Rotation.short,
    Common.aggregate,fixedTerm,Band.fixed,Band.A]

public lemma pair (t : Frame q r) :
    let u := Rotation.short (q+r-1) q q
    Rotation.combined (q+r-1) q 1 + Band.extraction q r =
      u * conj u - (u - Band.main q r) * Band.fixed q r -
        conj (u - Band.main q r) * Band.fixed q r := by
  have y : Forward.channel (q+r-1) q 1 q =
      Rotation.short (q+r-1) q q := by simp [Forward.channel,mu,Nat.div_self t.pos]
  have b : Band.extraction q r = 2*(Band.main q r:ℂ)*Band.fixed q r := by
    rw [Band.extraction,mul_assoc,←Complex.ofReal_mul,mul_assoc,←Complex.ofReal_mul,
      main_fixed,mul_comm (Band.A q r)]
  dsimp only
  rw [autocorrelation,t.prime.divisors,b]
  simp only [Finset.sum_insert (by simpa using t.prime.ne_one.symm :
    1 ∉ ({q} : Finset ℕ)),Finset.sum_singleton,mul_one,one_mul,t.prime.not_dvd_one,
    ite_false,ite_eq_left (dvd_refl _),ite_eq_left (dvd_mul_right _ _),
    first_channel t,y,map_neg,map_sub,Complex.conj_ofReal]
  ring

public lemma pair_error (t : Frame q r) :
    ‖Rotation.combined (q+r-1) q 1 + Band.extraction q r‖ ≤ 1200*cost q r := by
  let u := Rotation.short (q+r-1) q q
  have a : ‖u*conj u‖ ≤ 36*cost q r := by
    rw [norm_mul,Complex.norm_conj,←sq]
    exact (pow_le_pow_left₀ (norm_nonneg _) (prime_bound t) 2).trans (square_bound t)
  have b : ‖u - Band.main q r‖ * ‖(Band.fixed q r:ℂ)‖ ≤ 540*cost q r := by
    rw [Complex.norm_real,Real.norm_of_nonneg (positive_fixed q r).le]
    have c : 1 ≤ 15*(↑(q+r):ℝ)^2 := one_le_mul_of_one_le_of_one_le
      (by norm_num) (one_le_pow₀ (by exact_mod_cast t.total))
    have e := (Band.fixed_bound q r).trans (le_mul_of_one_le_left (by positivity) c)
    have z := gaussian_pos (q+r) q
    have y := size_nonneg q r
    refine (mul_le_mul (prime_short t) e (positive_fixed _ _).le (by positivity)).trans ?_
    linarith only [product_bound t]
  have c := cost_nonneg q r
  rw [pair t]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [norm_mul (_ - _),norm_mul (conj _),Complex.norm_conj]
  exact (add_le_add (add_le_add a b) b).trans (by linarith)

public theorem residue_bound (t : Frame q r) (e : 0 < d) (u : 0 < k) :
    ‖Band.residue q r d k‖ ≤ (↑(q*d):ℝ)^2 * (1200*cost q r) := by
  rw [Band.residue]
  have l := cost_nonneg q r
  rcases Nat.eq_or_lt_of_le (Nat.mul_pos e u) with b|h
  · have a : d=1 := by have := Nat.le_mul_of_pos_right d u; omega
    subst d
    rw [one_mul] at b
    subst k
    rw [mul_one,ite_eq_left rfl]
    exact (pair_error t).trans (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by exact_mod_cast t.pos)))
  rw [ite_eq_right h.ne',add_zero]
  have a : q < q*d*k := by
    rw [mul_assoc]
    simpa only [Nat.succ_eq_add_one,zero_add,mul_one] using Nat.mul_lt_mul_of_pos_left h t.pos
  exact (combined_high t (dvd_mul_right _ _) u a).trans
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

end TracePair.Compare

end
end MandelbrotArea.Periods.RadialSum
