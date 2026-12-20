module

public import MandelbrotArea.PassageMap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Uniform exclusion estimates at a dyadic exterior cutoff
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Passage
noncomputable section

open Periods Interior
variable {c x y z w v : ℂ} {n i j k m N : ℕ}
  {r R t s a ε δ σ : ℝ} {S U E : Set ℂ} {f g : ℂ → ℂ}

@[expose] public def cut (k : ℕ) : ℝ := 1-((4:ℝ)^k)⁻¹

public lemma cut_mem (p : 1 ≤ k) : 1/2 ≤ cut k ∧ cut k < 1 := by
  have h : (4:ℝ) ≤ 4^k := le_self_pow₀ (by norm_num) (by omega)
  have v := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4) h
  rw [one_div] at v
  unfold cut
  constructor
  · linarith
  exact sub_lt_self _ (by positivity)

public lemma lower (p : 1 ≤ k) (v : z ≠ 0) (m : ‖z‖ ≤ cut k) :
    1/(10*k:ℝ) ≤ ‖param z-tip‖ := by
  have y := m.trans_lt (cut_mem p).2
  have l := pole_bound y
  rw [pole_id v,norm_inv] at l
  have e : (4^k:ℝ)⁻¹ ≤ 1-‖z‖ := by unfold cut at m; linarith
  have b := Real.log_le_log (show 0 < 2/(1-‖z‖) by have := sub_pos.mpr y; positivity)
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) e)
  rw [div_inv_eq_mul,Real.log_mul (by norm_num) (by positivity),Real.log_pow] at b
  rw [one_div,inv_le_comm₀ (by positivity) (norm_pos_iff.mpr (avoids v y))]
  have n : (1:ℝ) ≤ k := by exact_mod_cast p
  linarith only [l,b,n,Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num),
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num))
      (Nat.cast_nonneg (α:=ℝ) k)]

/-- On each reciprocal scale cut there is a radial jump of order at
least the inverse logarithm of its distance to the circle. -/
public theorem jump (p : 1 ≤ k) :
    ∃ z : ℂ, 1/2 ≤ ‖z‖ ∧ ‖z‖ < 1 ∧
      1/(20*k:ℝ) ≤ ‖param z-param ((cut k:ℂ)*z)‖ := by
  have v : 0 < k := by omega
  obtain ⟨z,h,j,u⟩ := approach (show 0 < 1/(20*k:ℝ) by positivity)
  have a : 1/(10*k:ℝ) = 2*(1/(20*k:ℝ)) := by ring
  have b := (cut_mem p).1
  have x : 0 < cut k := by linarith
  refine ⟨z,?_,h,?_⟩
  · by_contra! m
    linarith only [a,u,lower p j (m.le.trans b),norm_nonneg (param z-tip)]
  have l := lower p (mul_ne_zero (Complex.ofReal_ne_zero.mpr x.ne') j) (by
    rw [norm_mul,Complex.norm_of_nonneg x.le]
    exact mul_le_of_le_one_right x.le h.le)
  have H := dist_triangle (param ((cut k:ℂ)*z)) (param z) tip
  rw [dist_comm _ (param z),dist_eq_norm,dist_eq_norm,dist_eq_norm] at H
  linarith only [l,a,u,H]

end
end MandelbrotArea.Passage
