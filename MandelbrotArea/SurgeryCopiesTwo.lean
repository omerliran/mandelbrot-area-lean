module

public import MandelbrotArea.SurgeryCopiesScale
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
# Reaching every marked point by two comparisons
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

@[expose] public def factor (K : ℝ) := (1 + growth K)*growth K

public lemma factor_pos (K : ℝ) : 0 < factor K :=
  mul_pos (add_pos one_pos (growth_pos K)) (growth_pos K)

public theorem Smooth.two (s : Smooth K h) (b : ‖x‖ ≤ 5/2) (e : 1/6 ≤ ‖y‖) :
    dist (h 0) (h x) ≤ factor K * dist (h 0) (h y) := by
  have t (z : ℂ) (u : ‖z‖ ≤ 4/3) :
      dist (h 0) (h z) ≤ growth K * dist (h 0) (h y) :=
    s.local_bound (by norm_num) (by rwa [dist_zero_right]) (by rwa [dist_zero_right])
  by_cases m : ‖x‖ ≤ 4/3
  · refine (t x m).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    rw [factor,add_mul,one_mul]
    exact le_add_of_nonneg_right (mul_self_nonneg _)
  have a : ‖x/2‖ = ‖x‖/2 := by rw [norm_div];norm_num
  have l : dist x (x/2) = ‖x/2‖ := by rw [dist_eq_norm,show x-x/2=x/2 by ring]
  have u := s.local_bound (a:=x/2) (x:=x) (y:=0)
    (by linarith) (by linarith) (by rw [dist_zero_left];linarith)
  rw [dist_comm (h (x/2)) (h 0)] at u
  refine (dist_triangle _ (h (x/2)) _).trans ((add_le_add le_rfl u).trans ?_)
  rw [← one_add_mul, factor,mul_assoc]
  exact mul_le_mul_of_nonneg_left (t _ (by linarith)) (add_nonneg zero_le_one (growth_pos _).le)
end Copies
end
end MandelbrotArea.Periods.Surgery
