module

public import MandelbrotArea.CubicCarveNear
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

/-!
# Bounded derivative in the short prefix
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Contraction Contraction.Carve Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
open MandelbrotArea.Univalent Univalent.Cut

namespace Trimmed

variable {c x y z v a b u : ℂ} {n i j k m q l : ℕ}
  {r R t s L C P M B A ε δ σ τ K : ℝ}
  {f g φ ψ : ℂ → ℂ}


/-- A large inverse chart must encounter the orbit of the critical
value. The cost of the intervening cuts only depends on the relative
clearance, even if the number of iterates is arbitrarily large. -/
public theorem detect (d : Carve.Budget C) (p : 0 < R) (q : 0 < τ)
    (b : ‖critical n c‖ < R) (l : i ≤ n)
    (a : ∀ j < i, τ*R^2 ≤ dist (critical (n-j) c) c)
    (e : ‖mulAt c (critical (n-i) c) i‖ * dist (critical (n-i) c) c ≤ R)
    (u : 512 * (τ*R) * ‖mulAt c (critical (n-i) c) i‖ ≤ limit C) :
    ∃ j ≤ i, ‖critical j c‖ < 1024*R ∧ τ*R*‖dyn c j‖ ≤ limit C := by
  by_contra! W
  have t : Expensive c R τ C i := fun j h _ _ _ v ↦ (W j h v.near).le
  obtain ⟨B,f,g,g₀,g₁,H,m⟩ := walking d p q t b l a
  have k := g₁.lower d p g₀
  have S : MapsTo ((quad c)^[i]) {critical (n-i) c} (ball 0 R) := by
    rintro _ rfl
    rw [critical_eq,← iterate_add_apply,Nat.add_sub_of_le l,← critical_eq]
    exact mem_ball_zero_iff.mpr b
  obtain ⟨z,w,Z⟩ := singleton_subset_iff.mp (H.inner k (singleton_subset_iff.mpr m) S)
  rw [← Z] at e u
  obtain ⟨P,D⟩ := close H p k (mem_ball_zero_iff.mp w).le e
  linarith only [W i le_rfl P,u,
    mul_le_mul_of_nonneg_left D (by positivity : 0 ≤ τ*R)]
end Trimmed

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
