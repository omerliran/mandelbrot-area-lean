module

public import MandelbrotArea.SurgeryRadialMap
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas



/-!
# Realizing any bounded score with controlled distortion
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal ComplexConjugate

namespace MandelbrotArea.Periods.Surgery
noncomputable section

namespace Copies

variable {c x y z w v a u : ℂ} {n i j m : ℕ}
  {r R t b s τ L C P B K ε δ k : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h H : ℂ ≃ₜ ℂ} {V : ↑components}
  {D : PlaneMap}

open Complex (I)

public lemma reach_mark (p : c ≠ (central V).val)
    (e : dist c (central V).val * jac V ≤ (16:ℝ)^m) : Mark c (normalize p m) := by
  refine ⟨by rw [at_zero];exact (central V).property,fun z u ↦ ?_,
    1,by norm_num [mem_ball_zero_iff],at_one _ _⟩
  apply component_sub V
  apply (center_estimate V).1
  have j := jac_pos V
  rw [mem_ball,distance,lt_div_iff₀ (by positivity)]
  have v := pow_lt_pow_left₀ (mem_ball_zero_iff.mp u) (norm_nonneg z)
    (Nat.succ_ne_zero (2*m))
  have h : (1/4:ℝ)^(2*m+1) = ((16:ℝ)^m * 4)⁻¹ := by
    rw [one_div,inv_pow,pow_succ,pow_mul,show (4:ℝ)^2=16 by norm_num]
  rw [Nat.succ_eq_add_one,h,← one_div,lt_div_iff₀ (by positivity)] at v
  linarith only [v,mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ ‖z‖^(2*m+1))]

public theorem realize (p : c ∉ centers) (V : ↑components) (m : ℕ)
    (e : score c V ≤ ((16:ℝ)^m)^2) :
    ∃ H, Limit (2*m+1) H ∧ Mark c H ∧ H 0 = (central V).val := by
  have b : c ≠ (central V).val := fun a ↦ p (a.symm ▸ (central V).property)
  exact ⟨normalize b m,normalize_limit b m,reach_mark b (le_of_sq_le_sq e (by positivity)),
    at_zero b m⟩
end Copies
end
end MandelbrotArea.Periods.Surgery
