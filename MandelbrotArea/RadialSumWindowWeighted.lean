module

public import MandelbrotArea.RadialSumWindowCells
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
# Sum over all components before sending the Taylor indices to infinity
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
variable {ξ : ↑components → ℂ}

/-- Any profile of weights on components, including profiles
depending on the finite set, with modulus bounded by one. -/
@[expose] public def profile (ξ : ↑components → ℂ) : Prop :=
  ∀ U, ‖ξ U‖ ≤ 1

public lemma weight_sum {Y : ↑components → ℂ} (h : profile ξ) (b : Summable Y) :
    Summable (fun U ↦ ξ U*Y U) := by
  apply Summable.of_norm_bounded b.norm
  intro U
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (h U)

public lemma full_sum (a : Scale s) (e : 1 < s) :
    Summable (fun U ↦ (change s U:ℂ)) := by
  apply summable_norm_iff.mp
  simp only [Complex.norm_real]
  exact (changes a e).summable.norm

@[expose] public def cell (s : ℝ) (ξ : ↑components → ℂ) (x : ℕ × ℕ) :=
  ∑' U, ξ U*delta s U x

@[expose] public def result (s : ℝ) (ξ : ↑components → ℂ) :=
  ∑' U, ξ U*(change s U:ℂ)

public theorem grid_sum (a : Scale s) (h : profile ξ) (F : Finset ℕ) :
    HasSum (fun U ↦ ξ U*(∑ x ∈ F ×ˢ F, delta s U x)) (∑ x ∈ F ×ˢ F, cell s ξ x) := by
  simp_rw [Finset.mul_sum]
  exact hasSum_sum fun x _ ↦ (weight_sum h (delta_cell a x)).hasSum

public theorem uniform_bound (a : Scale s) (e : 1 < s) (h : profile ξ) (F : Finset ℕ) :
    ‖(∑ x ∈ F ×ˢ F, cell s ξ x)-result s ξ‖ ≤ ∑' U, ‖error s F U‖ := by
  have D := (grid_sum a h F).sub (weight_sum h (full_sum a e)).hasSum
  rw [result,← D.tsum_eq]
  apply (norm_tsum_le_tsum_norm D.summable.norm).trans
  apply D.summable.norm.tsum_le_tsum _ (error_finite a e F)
  intro U
  rw [← mul_sub,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (h U)

public theorem reverse (a : Scale s) (e : 1 < s) (h : profile ξ) :
    Tendsto (fun F : Finset ℕ ↦ ∑ x ∈ F ×ˢ F, cell s ξ x) atTop (𝓝 (result s ξ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (uniform_bound a e h) (variation a e)
end Windows

end Average
end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
