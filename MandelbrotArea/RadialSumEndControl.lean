module

public import MandelbrotArea.RadialSumEndParseval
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
public import Mathlib.Analysis.Complex.SqrtDeriv

/-!
# Uniform control after subtracting the zero mode at the cusp
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Endpoint

open Susceptibility Rotation
open Real (circleAverage)
open Complex (I)
variable {u v : ℂ} {r s : ℕ}

public lemma branch_bound (h : ‖z‖ ≤ 1) : ‖W z‖ ≤ 3 ∧ ‖J z‖ ≤ 3 := by
  have r : ‖root z‖ ≤ 2 := by
    have s : ‖root z‖^2 ≤ 1+‖z‖ := by
      rw [←norm_pow,square]
      simpa only [norm_one] using norm_sub_le (1:ℂ) z
    nlinarith
  constructor
  · refine (norm_sub_le (1:ℂ) (root z)).trans ?_
    rw [norm_one];linarith
  refine (norm_add_le (1:ℂ) (root z)).trans ?_
  rw [norm_one];linarith

public lemma inv_bound (l : 1/2 ≤ ‖z‖) (h : ‖z‖ ≤ 1) : ‖(W z)⁻¹‖ ≤ 6 := by
  have y : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have i : (W z)⁻¹ * z = J z := by
    calc
      _ = (W z)⁻¹ * (W z * J z) := by rw [branch]
      _ = _ := inv_mul_cancel_left₀ (W_ne y) _
  have a := (branch_bound h).2
  rw [←i,norm_mul] at a
  nlinarith [norm_nonneg (W z)⁻¹]

public lemma vanishing (l : 1/2 ≤ ‖z‖) (h : ‖z‖ ≤ 1) (q : ℕ) :
    ‖(W z)⁻¹^q-1‖ ≤ q*6^q * (6*‖root z‖) := by
  have y := inv_bound l h
  have a : ‖∑ i ∈ Finset.range q, (W z)⁻¹^i‖ ≤ q*6^q := by
    apply (norm_sum_le _ _).trans
    suffices ∀ i ∈ Finset.range q, ‖(W z)⁻¹^i‖ ≤ 6^q by
      simpa only [Finset.card_range,nsmul_eq_mul] using
        (Finset.sum_le_card_nsmul (Finset.range q) (fun i ↦ ‖(W z)⁻¹^i‖) (6^q) this)
    intro i e
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) y i).trans (pow_le_pow_right₀
      (by norm_num) (Nat.le_of_lt (Finset.mem_range.mp e)))
  have b : (W z)⁻¹-1 = (W z)⁻¹ * root z := by
    have e := inv_mul_cancel₀ (W_ne (norm_ne_zero_iff.mp (by linarith : ‖z‖ ≠ 0)))
    rw [W, mul_sub,mul_one] at e
    exact sub_eq_iff_eq_add.mpr (by rw [add_comm];exact sub_eq_iff_eq_add.mp e)
  rw [←geom_sum_mul,b,norm_mul,norm_mul]
  exact mul_le_mul a (mul_le_mul_of_nonneg_right y (norm_nonneg _))
    (by positivity) (by positivity)

@[expose] public def cap (q : ℕ) : ℝ := 3^(q-1) * (q*6^q) * 3

public lemma bounded (l : 1/2 ≤ ‖z‖) (h : ‖z‖ ≤ 1) (q : ℕ) : ‖G q z‖ ≤ cap q := by
  rw [G,norm_mul,norm_mul,norm_neg,norm_div,norm_pow,Complex.norm_conj,norm_mul,
    Complex.norm_ofNat]
  by_cases e : z = 1
  · rw [e,root,sub_self,Complex.sqrt_zero,norm_zero,mul_zero,div_zero,zero_mul,zero_mul,cap]
    positivity
  have b := norm_pos_iff.mpr (root_ne e)
  calc
    _ ≤ 1 / (2*‖root z‖) * 3^(q-1) * (q*6^q*(6*‖root z‖)) := by
      refine mul_le_mul ?_ (vanishing l h q) (norm_nonneg _) (by positivity)
      exact mul_le_mul (div_le_div_of_nonneg_right h (by positivity))
        (pow_le_pow_left₀ (norm_nonneg _) (branch_bound h).1 _) (by positivity) (by positivity)
    _ = _ := by rw [cap];field_simp;ring

public lemma continuous_G (h : ‖z‖ ≤ 1) (e : z ≠ 1) (l : z ≠ 0) (q : ℕ) :
    ContinuousAt (G q) z := by
  have r := root_cont h
  have w : ContinuousAt W z := continuousAt_const.sub r
  have a := mul_ne_zero (two_ne_zero : (2:ℂ)≠0) (root_ne e)
  have b := W_ne l
  unfold G
  fun_prop (disch:=solve_by_elim)

end TracePair.Endpoint

end
end MandelbrotArea.Periods.RadialSum
