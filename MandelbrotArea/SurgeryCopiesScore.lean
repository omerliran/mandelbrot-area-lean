module

public import MandelbrotArea.SurgeryCopiesLimit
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
# The inner disk alone controls the component score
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

public lemma score_disk (p : 0 < B) (h : ball (central V).val b ⊆ M)
    (l : dist c (central V).val ≤ B*b) : score c V ≤ B^2 := by
  have a : b ≤ Edge.radius V := by
    apply (le_infDist ReturnRatio.exterior).mpr
    intro x hx
    rw [dist_comm]
    exact le_of_not_gt fun k ↦ hx (h (mem_ball.mpr k))
  apply pow_le_pow_left₀ (mul_nonneg dist_nonneg (jac_pos _).le)
  calc
    _ ≤ B * Edge.radius V * jac V := mul_le_mul_of_nonneg_right
      (l.trans (mul_le_mul_of_nonneg_left a p.le)) (jac_pos _).le
    _ ≤ B := by
      rw [mul_assoc]
      exact mul_le_of_le_one_right p.le (Edge.scales V).2

public theorem Limit.score_le (s : Limit K H) (p : ‖x‖ ≤ 5/2)
    (u : MapsTo H (ball (0:ℂ) (1/4)) M) (v : H 0 ∈ centers) :
    ∃ V : ↑components, (central V).val = H 0 ∧ score (H x) V ≤ factor K ^ 2 := by
  let a : ↑centers := ⟨H 0,v⟩
  have e : central (componentOf a) = a := center_bijection.1 (central_spec _)
  obtain ⟨b,_,m,l⟩ := s.disk p u
  refine ⟨componentOf a,congrArg Subtype.val e,score_disk (b:=b) (factor_pos K) ?_ ?_⟩
  · rw [e];exact m
  rw [e];exact l
end Copies
end
end MandelbrotArea.Periods.Surgery
