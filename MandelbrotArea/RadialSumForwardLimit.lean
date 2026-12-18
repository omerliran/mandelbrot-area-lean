module

public import MandelbrotArea.RadialSumForwardChoose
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
# The first nonzero inverse moment of the prime filter
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Forward

open Susceptibility
open Lauricella (K)

open Rotation Deform

@[expose] public def amplitude (q : ℕ) : ℂ :=
  (π:ℂ) / 60 * (q:ℂ)^3 * Deform.test q (inverseMoment (q-1)) / choose q

@[expose] public def small_part (q : ℕ) : ℝ :=
  (radicalValue q 1 ^2 + 4^q * (q:ℝ)^8)/(2*choose q)

@[expose] public def discrepancy (q : ℕ) : ℂ :=
  (Rotation.weight q:ℂ) * (small_part q:ℂ) + (q:ℂ)^4 * correction q / (2*choose q)

public theorem formula (t : q.Prime) :
    amplitude q = (Rotation.weight q:ℂ)*(1-(3/4:ℂ)^q) - discrepancy q := by
  have y : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have b : (q:ℂ) ≠ 0 := by exact_mod_cast t.ne_zero
  have h : (choose q:ℂ) ≠ 0 := by exact_mod_cast (choose_pos q).ne'
  rw [amplitude,exact_response t,main,scale_power t.pos,pair t,discrepancy,small_part]
  push_cast
  field_simp
  ring

public lemma small_bound (t : q.Prime) : 0 ≤ small_part q ∧ small_part q ≤ relative 8 q := by
  have h := choose_pos q
  constructor
  · unfold small_part
    positivity
  have l : 1 ≤ (q:ℝ) := by exact_mod_cast t.pos
  have u : (4:ℝ)^q ≤ 6^q := pow_le_pow_left₀ (by norm_num) (by norm_num) q
  have w := mul_le_mul_of_nonneg_right u (show 0 ≤ (q:ℝ)^8 by positivity)
  have y := (head_bound t).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ l (n:=8)))
  rw [small_part,relative]
  field_simp
  linarith only [y,w]

public theorem error_bound (t : q.Prime) :
    ‖discrepancy q‖ ≤ relative 8 q + 20*relative 6 q := by
  have h := choose_pos q
  rw [discrepancy]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (Rotation.weight_pos _).le,
      Real.norm_of_nonneg (small_bound t).1]
    exact (mul_le_of_le_one_left (small_bound t).1 (Rotation.weight_bound _)).trans
      (small_bound t).2
  rw [norm_div,norm_mul,norm_mul,norm_pow,Complex.norm_ofNat,Complex.norm_natCast,
    Complex.norm_real,Real.norm_of_nonneg h.le]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (correction_bound t)
    (by positivity)) (by positivity)).trans ?_
  rw [price,relative]
  exact le_of_eq (by ring)

public theorem inner_limit :
    Tendsto (fun n ↦ amplitude (Deform.prime n)) atTop (𝓝 1) := by
  have a := (relative_tendsto 8).add ((relative_tendsto 6).const_mul 20)
  rw [mul_zero,add_zero] at a
  have b : Tendsto (fun n ↦ discrepancy (Deform.prime n)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ error_bound (is_prime n)) (a.comp prime_tendsto))
  have h := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (show ‖(3/4:ℂ)‖ < 1 by rw [norm_div,Complex.norm_ofNat,Complex.norm_ofNat]; norm_num)
  have y := (weight_limit.mul ((h.comp prime_tendsto).const_sub 1)).sub b
  rw [sub_zero,sub_zero,mul_one] at y
  exact y.congr' (Eventually.of_forall fun n ↦ (formula (is_prime n)).symm)

end TracePair.Forward

end
end MandelbrotArea.Periods.RadialSum
