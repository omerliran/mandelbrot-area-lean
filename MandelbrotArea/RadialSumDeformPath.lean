module

public import Mathlib.Data.Nat.Nth

public import MandelbrotArea.RadialSumDeformPrime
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
# One explicit curve of prime-order phases reaching the unweighted area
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

@[expose] public def prime (n : ℕ) := Nat.nth Nat.Prime n

public lemma is_prime (n : ℕ) : (prime n).Prime := Nat.prime_nth_prime n

public lemma prime_tendsto : Tendsto prime atTop atTop :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop

@[expose] public def radius (q : ℕ) : ℂ := Real.exp (-2 * (Real.log q / q))

public lemma radius_inside (t : 0 < q) : Inside (radius q) := by
  have y : 1 ≤ (q:ℝ) := by exact_mod_cast t
  have a : 0 ≤ Real.log q / q := div_nonneg (Real.log_nonneg y) (Nat.cast_nonneg _)
  refine ⟨Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne',?_⟩
  rw [radius,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
  linarith

public theorem radius_tendsto : Tendsto radius atTop (𝓝 1) := by
  have h : Tendsto (fun q : ℕ ↦ Real.log q / q) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  unfold radius
  simpa only [comp_def,mul_zero,Real.exp_zero,Complex.ofReal_one] using
    Complex.continuous_ofReal.continuousAt.tendsto.comp (h.const_mul (-2)).rexp

@[expose] public def scaleAt (q : ℕ) := argument (radius q) 1

public theorem scale_tendsto : Tendsto scaleAt atTop (𝓝 1) := by
  unfold scaleAt
  simpa only [comp_def,argument_one,norm_one,one_pow,Complex.ofReal_one] using
    Complex.continuous_ofReal.continuousAt.tendsto.comp (radius_tendsto.norm.pow 2)

public lemma scale_decay (t : 0 < q) : ‖scaleAt q‖^q = ((q:ℝ)⁻¹)^4 := by
  have b : 0 < (q:ℝ) := by exact_mod_cast t
  rw [scaleAt,argument_norm _ norm_one,radius,Complex.norm_real,Real.norm_of_nonneg
    (Real.exp_pos _).le,pow_right_comm,← Real.exp_nat_mul,
    show (q:ℝ)*(-2*(Real.log q/q)) = -((2:ℕ)*Real.log q) by push_cast; field_simp,
    Real.exp_neg,Real.exp_nat_mul,Real.exp_log b,← inv_pow,← pow_mul]

public lemma scale_inside (t : 0 < q) : Inside (scaleAt q) := argument_inside (radius_inside t) norm_one

public theorem total_tendsto :
    Tendsto (fun n ↦ total (scaleAt (prime n))) atTop (𝓝 (total 1)) := by
  refine (continuous.continuousWithinAt (mem_closedBall_zero_iff.mpr norm_one.le)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨scale_tendsto.comp prime_tendsto,?_⟩)
  exact Eventually.of_forall fun n ↦ mem_closedBall_zero_iff.mpr (scale_inside (is_prime n).pos).2

@[expose] public def discrepancy (q : ℕ) :=
  (q:ℂ)^2 * amplitude (rotor q) (scaleAt q) + total (scaleAt q)

public theorem discrepancy_bound (t : q.Prime) :
    ‖discrepancy q‖ ≤ volume.real Periods.attracting * (((q:ℝ)⁻¹)^2 + ((q:ℝ)⁻¹)^4) := by
  have h := prime_error t (primitive t.pos) (scale_inside t.pos).2
  have b : (q:ℝ) ≠ 0 := by exact_mod_cast t.ne_zero
  rwa [scale_decay t.pos,show ((q:ℝ)^2+1)*((q:ℝ)⁻¹)^4 = ((q:ℝ)⁻¹)^2+((q:ℝ)⁻¹)^4 by
    field_simp] at h

public theorem discrepancy_tendsto :
    Tendsto (fun n ↦ discrepancy (prime n)) atTop (𝓝 0) := by
  have h : Tendsto (fun n ↦ ((prime n:ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp prime_tendsto)
  have u := ((h.pow 2).add (h.pow 4)).const_mul (volume.real Periods.attracting)
  norm_num only [zero_pow,OfNat.ofNat_ne_zero,ne_eq,not_false_eq_true,zero_add,mul_zero] at u
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u
      (fun _ ↦ norm_nonneg _) (fun n ↦ discrepancy_bound (is_prime n)))

public theorem selected_tendsto :
    Tendsto (fun n ↦ 2 * ((prime n:ℂ)^2 * amplitude (rotor (prime n)) (scaleAt (prime n))))
      atTop (𝓝 (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w)) := by
  have h := (discrepancy_tendsto.sub total_tendsto).const_mul (2:ℂ)
  rw [unweighted_total]
  simpa only [discrepancy,add_sub_cancel_right,zero_sub,mul_neg,neg_mul] using h

end TracePair.Deform

end
end MandelbrotArea.Periods.RadialSum
