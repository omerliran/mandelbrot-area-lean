module

public import MandelbrotArea.SurgeryShadowProject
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
/-!
# A one-sided test producing a zero in the half disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Visits Renorm.Expansion Renorm.Envelope
namespace Shadow

variable {c x y z w v a b g d u : ℂ} {n i j k m q : ℕ}
  {r R t s L C P M B A ε δ σ : ℝ} {V : ↑components}
  {X Y Z G D E : ℕ → ℂ} {I : Finset ℕ}
variable {F : ℂ → ℂ}

/-- The projected boundary motion can be arbitrarily large and nonlinear. -/
public theorem interior_zero (p : 0 < R) (w : ‖v‖ = 1) (f : Differentiable ℂ F)
    (m : F c ≠ 0)
    (h : ∀ a ∈ sphere c R, 3*‖F c‖ ≤ projection R c v a (F a-F c)) :
    ∃ z ∈ closedBall c (R/2), F z = 0 := by
  let H := fun z ↦ (R:ℂ)*v * dslope F c z
  have b : AnalyticOnNhd ℂ H univ :=
    fun z _ ↦ analyticAt_const.mul (f.analyticAt z).dslope
  have a (z) (e : z ∈ sphere c R) : 3*‖F c‖ ≤ (H z).re := by
    have t : z-c ≠ 0 := sub_ne_zero.mpr (dist_pos.mp (p.trans_eq (mem_sphere.mp e).symm))
    have y := sub_smul_dslope F c z
    rw [smul_eq_mul] at y
    simpa only [projection,← y,mul_div_cancel_left₀ _ t,H] using h z e
  apply Return.zero_of_comparison (G:=fun z ↦ F z-F c) (half_pos p)
    f (f.sub_const _) (mem_closedBall_self (half_pos p).le) (sub_self _)
  intro z e
  have d := mem_sphere.mp e
  have u := real_lower p b a (mem_closedBall.mpr (d.trans_le (half_le_self p.le)))
  have j := u.trans (Complex.re_le_norm _)
  unfold H at j
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le,w,mul_one] at j
  have y := sub_smul_dslope F c z
  rw [smul_eq_mul] at y
  rw [sub_sub_cancel,← y,norm_mul,← dist_eq_norm,d]
  linarith only [j,norm_pos_iff.mpr m]
end Shadow

end
end MandelbrotArea.Periods.Surgery
