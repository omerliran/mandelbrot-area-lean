module

public import MandelbrotArea.CubicCarveDetect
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
# Control before the squaring step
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


/-- The derivative before the last step is bounded independently of
the radius factor T in the starting position. -/
public theorem scale (d : Carve.Budget C) (p : 0 < r) (q : 1 ≤ A) (t : 1 ≤ K)
    (b : ‖critical n c‖ = r) (l : i ≤ n)
    (a : ∀ j < i, K*r^2 ≤ dist (critical (n-j) c) c)
    (h : dist (critical (n-i) c) c ≤ K*r^2)
    (u : 2*r*‖mulAt c (critical (n-i) c) i‖ ≤ A) :
    ∃ j ≤ i, ‖critical j c‖ < 2048*A*K*r ∧
      r*‖dyn c j‖ ≤ 2*A*limit C := by
  have t₀ := zero_lt_one.trans_le t
  have q₀ := zero_lt_one.trans_le q
  let R := 2*A*K*r
  let τ := 1/(4*A^2*K)
  have P : 0 < R := by unfold R; positivity
  have Q : 0 < τ := by unfold τ; positivity
  have J : τ*R^2 = K*r^2 := by unfold R τ; field_simp; ring
  have H : τ*R*(2*A) = r := by unfold R τ; field_simp; ring
  have V : ‖critical n c‖ < R := by
    rw [b]
    unfold R
    linarith only [mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le q t) p.le,p]
  let F := ‖mulAt c (critical (n-i) c) i‖
  have F₀ : 0 ≤ F := norm_nonneg _
  have G : F * dist (critical (n-i) c) c ≤ R := by
    unfold R
    change 2*r*F ≤ A at u
    linarith only [mul_le_mul_of_nonneg_left h F₀,
      mul_le_mul_of_nonneg_right u (show 0 ≤ K*r by positivity),
      show 0 < A*K*r by positivity]
  have B : 512*(τ*R)*F ≤ limit C := by
    apply le_of_mul_le_mul_right _ (show 0 < 2*A by positivity)
    have L : 1024 ≤ limit C := by unfold limit; linarith only [d.1]
    change 2*r*F ≤ A at u
    linarith only [congrArg (fun x : ℝ ↦ x*F) H,
      mul_le_mul_of_nonneg_right L q₀.le,u,q₀]
  obtain ⟨j,y,z,w⟩ := detect d P Q V l (by rw [J]; exact a) G B
  refine ⟨j,y,by unfold R at z; linarith only [z],?_⟩
  rw [← H]
  linarith only [mul_le_mul_of_nonneg_right w q₀.le]
end Trimmed

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
