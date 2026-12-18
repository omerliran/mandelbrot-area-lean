module

public import MandelbrotArea.RadialSumPairModel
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
# Selecting distinct period contributions in the first Taylor order
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair

open Susceptibility
open Lauricella (K)

namespace Means

open Bornology

public lemma one_exponent : 1 ≤ exponent :=
  (reserve 0).trans (budget_le 0)

public lemma positive_full (j : ℕ) : 0 < full j :=
  (diagonal_pos j).trans_le (average_le j j)

public theorem period_model {P r : ℕ} (a : r+2 ≤ P) (j : ℕ) :
    full j ≤ model (((2:ℝ)^P)⁻¹^r) r ((2^(20*P))⁻¹) exponent j := by
  let f := fun i ↦ Nat.pair (P+2+i) 1
  have v (i : ℕ) : atPeriod (f i) = P+2+i := by simp [atPeriod,f]
  have u (i : ℕ) : atOrder (f i) = 1 := by simp [atOrder,f]
  have t : Injective f := by
    intro i l e
    have m := congrArg atPeriod e
    rwa [v,v,Nat.add_left_cancel_iff] at m
  let s := (Finset.range r).image f
  have b : s.card = r := by rw [show s = _ from rfl,Finset.card_image_of_injective _ t,
    Finset.card_range]
  have y : 0 ≤ ((2:ℝ)^P)⁻¹ := by positivity
  have c : ((2:ℝ)^P)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have z (i : ℕ) (g : i ∈ s) (l : ℕ) (h : 0 < l) :
      weight i l ≤ ((2:ℝ)^P)⁻¹ * amount i ^ l := by
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp g
    have b : 3 ≤ atPeriod (f q) := by rw [v]; omega
    have e : P ≤ atPeriod (f q) - 2 := by rw [v]; omega
    rw [← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) e)
      (weight_nonneg _ _)).trans (centered b h)
  have h (i : ℕ) (g : i ∈ s) : ((2:ℝ)^(20*P))⁻¹ ≤ amount i := by
    obtain ⟨q,m,rfl⟩ := Finset.mem_image.mp g
    have d := Finset.mem_range.mp m
    rw [amount,v,u]
    refine le_trans ?_ (slope_lower (by omega))
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  simpa only [b] using selected_full s z h y c j

@[expose] public def normalized (j : ℕ) := full j / exponent ^ j

public lemma normalized_pos (j : ℕ) : 0 < normalized j :=
  div_pos (positive_full j) (pow_pos exponent_pos _)

public theorem normalized_model {P r : ℕ} (a : r+2 ≤ P) (j : ℕ) :
    normalized j ≤ ((2:ℝ)^(P*r))⁻¹ +
      r * (1 - ((2:ℝ)^(20*P))⁻¹ / exponent)^j := by
  refine (div_le_div_of_nonneg_right (period_model a j) (pow_pos exponent_pos _).le).trans_eq ?_
  rw [model,add_div,mul_div_cancel_right₀ _ (pow_ne_zero _ exponent_pos.ne'),
    mul_div_assoc,← div_pow,sub_div,div_self exponent_pos.ne',inv_pow,pow_mul _ P r]

end Means

end TracePair

end
end MandelbrotArea.Periods.RadialSum
