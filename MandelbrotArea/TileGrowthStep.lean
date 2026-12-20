module

public import MandelbrotArea.TileGrowthSpan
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
# Derivative estimates from two successive diameters
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
noncomputable section

open Expansion Tip Julia Visits

variable {c x y z w : ℂ} {n i j k m q N : ℕ} {U V S : Set ℂ}
  {r R b B t T L ε δ η : ℝ}

public lemma tangent (h : IsCompact S) (a : x ∈ S) (g : MapsTo (quad c) S U)
    (u : Bornology.IsBounded U) :
    2*‖x‖*diam S ≤ diam U + 2*diam S ^ 2 := by
  obtain ⟨y,b,z,d,e⟩ := endpoints h ⟨x,a⟩
  have H := dist_le_diam_of_mem u (g b) (g d)
  rw [chord,e] at H
  have A : 2*‖x‖ ≤ ‖y+z‖+2*diam S := by
    have a₀ := dist_le_diam_of_mem h.isBounded a b
    have a₁ := dist_le_diam_of_mem h.isBounded a d
    rw [dist_eq_norm] at a₀ a₁
    have t := norm_add_le (y+z) (x-y+(x-z))
    rw [show y+z+(x-y+(x-z)) = 2*x by ring,norm_mul,Complex.norm_ofNat] at t
    linarith only [t,norm_add_le (x-y) (x-z),a₀,a₁]
  linarith only [H,mul_le_mul_of_nonneg_right A (show 0 ≤ diam S from diam_nonneg)]

/-- A uniform bound, including pieces that meet the critical point. -/
public lemma coarse (h : IsCompact S) (p : IsConnected S)
    (a : x ∈ S) (g : MapsTo (quad c) S U) (u : Bornology.IsBounded U) :
    2*‖x‖*diam S ≤ 9*diam U := by
  linarith only [span_bound h p g u,tangent h a g u]

/-- The constant can be taken arbitrarily close to one when the
diameter is small relative to the distance to the critical point. -/
public lemma fine (h : IsCompact S) (a : x ∈ S) (g : MapsTo (quad c) S U)
    (u : Bornology.IsBounded U) (l : 1 < L) (v : L*diam S ≤ (L-1)*‖x‖) :
    2*‖x‖*diam S ≤ L*diam U := by
  have w := mul_le_mul_of_nonneg_left (tangent h a g u) (zero_le_one.trans l.le)
  linarith only [w,mul_le_mul_of_nonneg_right v (show 0 ≤ diam S from diam_nonneg)]

end
end MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
