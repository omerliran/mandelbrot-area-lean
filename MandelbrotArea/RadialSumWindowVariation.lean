module

public import MandelbrotArea.RadialSumWindowMass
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

import Mathlib.Analysis.Complex.Poisson
/-!
# Total error of finite projections in the signed correction series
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


namespace Fold
variable {Q K B₀ E J T₀ : ℝ} {v' : Turn}
variable {e : Edge} {h g₀ : ℂ → ℂ}

namespace Average
variable {A₀ B₁ : ℝ} {i₀ : ι}

namespace Windows
variable {F G : Finset ℕ} {u v₀ : ℕ → ℂ} {D₀ : Finset (ℕ × ℕ)}

/-- Error after restricting both Taylor indices to the same finite
set in every component. -/
@[expose] public def error (s : ℝ) (F : Finset ℕ) (U : ↑components) :=
  (∑ x ∈ F ×ˢ F, delta s U x) - (change s U:ℂ)

public lemma norm_error (a : Scale s) (F : Finset ℕ) (U : ↑components) :
    ‖error s F U‖ = ‖actualPart s F U-assigned s F U-change s U‖ := by
  rw [error,delta_eq a,← Complex.ofReal_sub,Complex.norm_real]

public lemma error_finite (a : Scale s) (e : 1 < s) (F : Finset ℕ) :
    Summable (fun U ↦ ‖error s F U‖) := by
  simp_rw [norm_error a]
  exact ((conserve a e F).summable.sub (changes a e).summable).norm

public lemma error_bound (a : Scale s) (e : 1 < s) (F : Finset ℕ) :
    (∑' U, ‖error s F U‖) ≤
      (∑' U, ‖actualPart s F U-potential s (extended U)‖) +
      (∑' U, ‖assigned s F U-prediction s U‖) := by
  have A := ((parent_sum a e F).sub (sum_parents a e)).norm
  have B := ((assigned_sum a e F).summable.sub (predictions a e).summable).norm
  rw [← A.tsum_add B]
  apply (error_finite a e F).tsum_le_tsum _ (A.add B)
  intro U
  rw [norm_error a,change,sub_sub_sub_comm]
  exact norm_sub_le _ _

/-- Coordinate projection converges in total variation over all
components. This includes the cost of every predicted edge. -/
public theorem variation (a : Scale s) (e : 1 < s) :
    Tendsto (fun F ↦ ∑' U, ‖error s F U‖) atTop (𝓝 0) := by
  have H := (actual_l1 a e).add (assigned_l1 a e)
  rw [zero_add] at H
  exact squeeze_zero (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (error_bound a e) H
end Windows

end Average
end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
