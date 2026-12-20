module

public import MandelbrotArea.RadialSumQuadraticKernel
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
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Compare the parent fixed point index and its iterate
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

namespace Quadratic
open scoped Classical
variable {s₁ s₂ : ℕ} {x₀ y₀ : ℂ}

open Susceptibility Polynomial
variable {v : Turn} {a₀ b₀ : ℂ}

public lemma power_variance (a : ℂ) (t : ‖b‖ = 1) (e : b^q = 1) :
    ‖a^q-1‖^2 ≤ (q:ℝ)* (∑ i ∈ Finset.range q, (‖a‖^2)^i)*‖a-b‖^2 := by
  have g := geom_sum₂_mul a b q
  rw [e] at g
  rw [← g,norm_mul,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have v := norm_sum_le (Finset.range q) (fun i ↦ a^i*b^(q-1-i))
  simp only [norm_mul,norm_pow,t,one_pow,mul_one] at v
  apply (pow_le_pow_left₀ (norm_nonneg _) v 2).trans
  have y := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range q)
    (fun _ ↦ (1:ℝ)) (fun i ↦ ‖a‖^i)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,
    fun i ↦ pow_right_comm ‖a‖ i 2] at y
  exact y

public theorem power_kernel (p : 0 < q) (s : 1 < ‖a‖)
    (t : ‖b‖ = 1) (e : b^q = 1) :
    ((a+b)/(a-b)).re ≤ (q:ℝ)*kernel (a^q) := by
  have h : 0 < ‖a-b‖^2 := sq_pos_of_pos
    (norm_pos_iff.mpr (sub_ne_zero.mpr fun v ↦ s.ne (by rw [v,t])))
  have j : 0 < ‖a^q-1‖^2 := sq_pos_of_pos
    (norm_pos_iff.mpr (sub_ne_zero.mpr fun v ↦ (one_lt_pow₀ s p.ne').ne' (by
      rw [← norm_pow,v,norm_one])))
  rw [kernel,half_real,half_real,t,norm_one,one_pow,← mul_div_assoc,
    div_le_div_iff₀ h j,norm_pow,pow_right_comm ‖a‖ q 2]
  have r := mul_le_mul_of_nonneg_left (power_variance a t e)
    (show 0 ≤ ‖a‖^2-1 by nlinarith only [s])
  rw [← geom_sum_mul (‖a‖^2) q]
  linarith only [r]

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
