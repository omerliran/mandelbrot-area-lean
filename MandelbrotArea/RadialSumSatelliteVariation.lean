module

public import MandelbrotArea.RadialSumSatelliteDerivative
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
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

/-!
# Uniform derivative comparison throughout the high-order family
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

variable {v : Turn} {Z L H : ℂ → ℂ} {t δ M : ℝ}

namespace Reciprocal
open scoped ENNReal
variable {ι : Type} {Y : ι → ℂ → ℂ} {I : Finset ι} {S D : Set ℂ} {A C : ℝ}
open TracePair TracePair.Moving

variable {P : ℕ → Set ℂ} {W : ι → ℕ → Set ℂ}

namespace High
variable {Q K B₀ E J T₀ : ℝ} {v' : Turn}

public lemma variation_bound (g : BoundedCollar U δ M) (b : ‖z‖ ≤ 2)
    (l : ‖z-v.val‖ ≤ δ) : ‖variation U v z‖ ≤ 4*M*‖z-v.val‖ := by
  have k : variation U v z =
      v.val^2*(deriv (extended U) v.val - deriv (extended U) z) +
        (v.val+z)*(v.val-z)*deriv (extended U) z := by
    unfold variation
    ring
  have a := norm_add_le v.val z
  rw [unit_norm] at a
  rw [k]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_pow,unit_norm,one_pow,one_mul,norm_sub_rev,
    norm_mul,norm_mul,norm_sub_rev v.val]
  have y := mul_le_mul (mul_le_mul_of_nonneg_right
    (show ‖v.val+z‖ ≤ 3 by linarith only [a,b]) (norm_nonneg (z-v.val)))
    (g.slope z (g.inner l)) (norm_nonneg _) (by positivity)
  linarith only [g.tangent l,y]

/-- A uniform estimate on the derivative that keeps the full Dirichlet weight. -/
public theorem error_bound (g : Ready U Q δ M) (x : Above Q) (a : z ∈ ball (0:ℂ) 1) :
    ‖deriv (error U x.val) z‖ ≤ (4*M*span U Q) * ‖deriv (coord U x) z‖ := by
  obtain ⟨k,t⟩ := reach g x.property a
  rw [error_deriv g x.property a,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (variation_bound g.toBoundedCollar k (t.trans g.deep)).trans
    (mul_le_mul_of_nonneg_left t (mul_nonneg (by norm_num) g.positive.le))

end High
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
