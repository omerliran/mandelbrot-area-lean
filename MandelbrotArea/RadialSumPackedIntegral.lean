module

public import MandelbrotArea.RadialSumPackedBase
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
# The averaging functional and its invariance equation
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

@[expose] public def evaluate (s : ℝ) (f : ℂ → ℂ) := ∑' n, layer s n f

public lemma control (a : Scale s) (b : ∀ z ∈ ball (0:ℂ) 1, ‖f z‖ ≤ C) :
    Summable (fun n ↦ layer s n f) ∧ ‖evaluate s f‖ ≤ alpha*(C*π) := by
  have H := (hasSum_geometric_of_lt_one (mass_nn (by decide : 3 ≤ 4))
    (mass_lt (by decide))).mul_right (C*π)
  rw [alpha,one_div]
  exact majorize H (estimate a b)

public lemma bounded (h : ContinuousOn f (closedBall 0 1)) :
    ∃ C, ∀ z ∈ ball (0:ℂ) 1, ‖f z‖ ≤ C := by
  obtain ⟨C,t⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn h
  exact ⟨C,fun _ m ↦ t _ (ball_subset_closedBall m)⟩

public lemma converges (a : Scale s) (h : ContinuousOn f (closedBall 0 1)) :
    Summable (fun n ↦ layer s n f) := by
  obtain ⟨C,t⟩ := bounded h
  exact (control a t).1

public lemma across (a : Scale s) (h : ContinuousOn f (closedBall 0 1)) :
    Summable (fun x : Turn × ℕ ↦ (discount 4 x.1:ℂ) * layer s x.2 (f ∘ insert s x.1)) := by
  obtain ⟨C,t⟩ := bounded h
  have h₁ := discount_sum (by decide : 3 ≤ 4)
  have h₂ := (hasSum_geometric_of_lt_one (mass_nn (by decide : 3 ≤ 4))
    (mass_lt (by decide))).mul_right (C*π)
  apply Summable.of_norm_bounded
    (summable_mul_of_summable_norm h₁.summable.norm h₂.summable.norm)
  rintro ⟨v,n⟩
  change ‖(discount 4 v:ℂ) * layer s n (f ∘ insert s v)‖ ≤ discount 4 v*(mass 4^n*(C*π))
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (nn _ _)]
  exact mul_le_mul_of_nonneg_left (estimate a (fun _ m ↦ t _ (maps a v m)) n) (nn _ _)

/-- Functional equation for the common average. -/
public theorem identity (a : Scale s) (h : ContinuousOn f (closedBall 0 1)) :
    HasSum (fun v ↦ (discount 4 v:ℂ)*evaluate s (f ∘ insert s v))
      (evaluate s f - ∫ z in ball (0:ℂ) 1, f z) := by
  have G := (across a h).hasSum.prod_fiberwise (g:=fun v : Turn ↦
    (discount 4 v:ℂ)*evaluate s (f ∘ insert s v)) fun v ↦
      (converges a (compose a v h)).hasSum.mul_left _
  have y := (across a h).tsum_prod
  have D : Summable (uncurry fun (v : Turn) n ↦ (discount 4 v:ℂ)*layer s n (f ∘ insert s v)) :=
    across a h
  rw [y,← D.tsum_comm] at G
  have E := (converges a h).tsum_eq_zero_add
  change evaluate s f = layer s 0 f + _ at E
  rw [E,layer,add_sub_cancel_left]
  exact G

end Average
end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
