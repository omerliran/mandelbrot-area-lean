module

public import MandelbrotArea.RadialSumInnerTail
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
# Exact normalized interior asymptotic of the prime filtered Cauchy transform
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Inner

open Susceptibility Rotation Deform Forward
open Real (circleAverage)
open Product (particle)
variable {u v : ℂ}

@[expose] public def core (q : ℕ) (b : ℂ) : ℂ :=
  (π:ℂ)/60 * (q:ℂ)^3 * shifted q b / Forward.choose q

public lemma core_bound (t : q.Prime) (e : ‖b‖*65536 ≤ 1/2)
    (l : ‖b‖ ≤ B * (3/128)^q) :
    ‖core q b - Forward.amplitude q‖ ≤ (104*65536*B) * relative 13 q := by
  have d : inverseMoment (q-1) = power q := by
    funext x
    rw [inverseMoment,power,show q-1+2=q+1 by have := t.pos; omega]
  have h := choose_pos q
  rw [core,Forward.amplitude,d,←sub_div,←mul_sub,norm_div,norm_mul,norm_mul,norm_div,norm_pow,
    Complex.norm_ofNat,Complex.norm_natCast,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le,Real.norm_of_nonneg h.le]
  have y := (shifted_tail t e).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right l (by norm_num : (0:ℝ) ≤ 65536))
    (by unfold control; positivity : 0 ≤ control q)) (by norm_num : (0:ℝ) ≤ 2))
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left y
    (by positivity : 0 ≤ π/60 * (q:ℝ)^3)) h.le).trans_eq ?_
  rw [control,Forward.relative,show (6:ℝ) = 256*(3/128) by norm_num,mul_pow]
  field_simp
  ring

public theorem core_limit {z : ℕ → ℂ} (l : ∀ᶠ n in atTop, ‖z n‖ ≤ B * (3/128)^(Deform.prime n)) :
    Tendsto (fun n ↦ core (Deform.prime n) (z n)) atTop (𝓝 1) := by
  have y := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/128)
    (by norm_num)).comp prime_tendsto).const_mul B
  rw [mul_zero] at y
  have u := ((relative_tendsto 13).comp prime_tendsto).const_mul (104*65536*B)
  rw [mul_zero] at u
  have a : Tendsto (fun n ↦ core (Deform.prime n) (z n) - Forward.amplitude (Deform.prime n))
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ u)
    filter_upwards [l,y.eventually_lt_const (by norm_num : (0:ℝ)<1/131072)] with n e d
    exact core_bound (is_prime n) (by linarith [e.trans_lt d]) e
  simpa only [sub_add_cancel,zero_add] using a.add inner_limit

@[expose] public def normalized (q : ℕ) (b : ℂ) :=
  -(π:ℂ) * (q:ℂ)^3 * transform q b / (60 * (Forward.choose q:ℂ) * b^q)

public theorem normalized_limit {z : ℕ → ℂ}
    (l : ∀ᶠ n in atTop, ‖z n‖ ≤ B * (3/128)^(Deform.prime n))
    (h : ∀ᶠ n in atTop, z n ≠ 0) :
    Tendsto (fun n ↦ normalized (Deform.prime n) (z n)) atTop (𝓝 1) := by
  have y := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/128)
    (by norm_num)).comp prime_tendsto).const_mul B
  rw [mul_zero] at y
  refine (core_limit l).congr' ?_
  filter_upwards [l,h,y.eventually_lt_const (by norm_num : (0:ℝ)<1/256)] with n e d a
  have i := transform_eq (is_prime n) (b:=z n) (by linarith [e.trans_lt a])
  rw [core,normalized,neg_mul,neg_mul,← mul_neg,i]
  have u : (Forward.choose (Deform.prime n):ℂ) ≠ 0 := by exact_mod_cast (choose_pos _).ne'
  field_simp

public theorem sample_limit (h : z ≠ 0) :
    Tendsto (fun n ↦ normalized (Deform.prime n) (z*(3/128)^(Deform.prime n))) atTop (𝓝 1) := by
  refine normalized_limit (B:=‖z‖) (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
  · rw [norm_mul,norm_pow,norm_div,Complex.norm_ofNat,Complex.norm_ofNat]
  exact mul_ne_zero h (pow_ne_zero _ (by norm_num))

end TracePair.Inner

end
end MandelbrotArea.Periods.RadialSum
