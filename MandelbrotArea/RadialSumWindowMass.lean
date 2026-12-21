module

public import MandelbrotArea.RadialSumWindowConserve
public import MandelbrotArea.RadialSumWindowScheffe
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
# Absolute convergence of the projected areas over all components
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

public theorem base_total :
    Tendsto (fun F ↦ ∑' U, cost (cut F U)) atTop (𝓝 (volume.real attracting)) := by
  rw [← component_total.tsum_eq]
  exact tendsto_tsum_of_dominated_convergence component_total.summable cost_limit
    (Eventually.of_forall fun F U ↦ (Real.norm_of_nonneg (cost_nn _)).trans_le (cut_le F U))

public theorem actual_total (a : Scale s) (e : 1 < s) :
    Tendsto (fun F ↦ ∑' U, actualPart s F U) atTop
      (𝓝 (∑' U, potential s (extended U))) := by
  apply tendsto_tsum_of_dominated_convergence
    (component_total.summable.mul_left (cap s)) (actual_limit a)
  exact Eventually.of_forall fun F U ↦
    (Real.norm_of_nonneg (positive _ _)).trans_le (cut_total a e F U)

public theorem assigned_total (a : Scale s) (e : 1 < s) :
    Tendsto (fun F ↦ ∑' U, assigned s F U) atTop (𝓝 (∑' U, prediction s U)) := by
  simp_rw [(assigned_sum a e _).tsum_eq,(predictions a e).tsum_eq]
  exact (actual_total a e).sub base_total

public theorem actual_l1 (a : Scale s) (e : 1 < s) :
    Tendsto (fun F ↦ ∑' U, ‖actualPart s F U-potential s (extended U)‖) atTop (𝓝 0) :=
  scheffe (fun _ _ ↦ positive _ _) (fun _ ↦ positive _ _) (parent_sum a e)
    (sum_parents a e) (actual_limit a) (actual_total a e)

public theorem assigned_l1 (a : Scale s) (e : 1 < s) :
    Tendsto (fun F ↦ ∑' U, ‖assigned s F U-prediction s U‖) atTop (𝓝 0) :=
  scheffe (assigned_nn _) (prediction_nn _) (fun _ ↦ (assigned_sum a e _).summable)
    (predictions a e).summable (assigned_limit a) (assigned_total a e)
end Windows

end Average
end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
