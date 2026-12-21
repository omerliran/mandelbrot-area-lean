module

public import MandelbrotArea.RadialSumPackedLinear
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
# One common average computes the potential for every parent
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

/-- The test function used to recover all generations issued
from a single chart. -/
@[expose] public def density (f : ℂ → ℂ) (z : ℂ) : ℂ := (‖deriv f z‖^2:ℝ)

public lemma density_eq (a : Scale s) (v : Turn)
    (h : AnalyticOnNhd ℂ f (ball 0 1)) :
    EqOn (density (child s v f))
      (fun z ↦ (discount 4 v:ℂ) * (density f ∘ insert s v) z) (ball 0 1) := by
  intro z m
  rw [density,(child_deriv a v (h _ (maps a v m)).differentiableAt).deriv,
    norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg (ratio_positive v).le,
    unit_norm,mul_one,mul_pow,mul_comm,ratio_power,Complex.ofReal_mul]
  rfl

public lemma density_integral (h : AnalyticOnNhd ℂ f (ball 0 1)) :
    (∫ z in ball (0:ℂ) 1, density f z) = (cost f:ℂ) := by
  have C : ContinuousOn (deriv f) (ball 0 1) :=
    fun z m ↦ (h z m).deriv.continuousAt.continuousWithinAt
  unfold density
  rw [integral_complex_ofReal,integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (fun _ ↦ sq_nonneg _))
    ((C.norm.pow 2).aestronglyMeasurable measurableSet_ball)]
  rfl

public lemma density_layer (a : Scale s) (h : AnalyticOnNhd ℂ f (ball 0 1)) (n : ℕ) :
    layer s n (density f) = (level s n f:ℂ) := by
  induction n generalizing f with
  | zero => exact density_integral h
  | succ n ih =>
    rw [layer,level,Complex.ofReal_tsum]
    apply tsum_congr
    intro v
    rw [← ih (child_analytic a v h),layer_congr a (density_eq a v h),layer_mul]

public theorem recover (a : Scale s) (h : AnalyticOnNhd ℂ f (ball 0 1)) :
    evaluate s (density f) = (potential s f:ℂ) := by
  simp only [evaluate,density_layer a h,potential,Complex.ofReal_tsum]

public theorem value (a : Scale s) (U : ↑components) :
    evaluate s (density (extended U)) = (potential s (extended U):ℂ) :=
  recover a (Moments.dirichlet U)

end Average
end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
