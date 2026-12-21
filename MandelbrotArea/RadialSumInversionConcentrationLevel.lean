module

public import MandelbrotArea.RadialSumInversionSeries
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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Area of the level sets of a single logarithmic loss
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



variable {φ : ℂ → ℝ≥0∞} {G : ι → ℂ → ℂ}
namespace Moments
variable {l : ℕ} {w₀ : ℝ}
namespace Inversion
open Passage
variable {E Y₀ : Set ℂ} {u v₁ : ℂ → ℂ} {J P₀ : ℝ}

namespace Concentration
variable {P₁ : Polynomial ℂ} {Z₁ : Set ℂ}

/-- The logarithmic loss from a single root. Its value at the root itself
is irrelevant for integration. -/
@[expose] public def loss (t : ℝ) (a z : ℂ) := max 0 (Real.log (t/‖z-a‖^2))

public lemma loss_nn (t : ℝ) (a z : ℂ) : 0 ≤ loss t a z := le_max_left _ _

public lemma measurable_loss (t : ℝ) (a : ℂ) : Measurable (loss t a) :=
  measurable_const.max (measurable_const.div
    ((measurable_id.sub measurable_const).norm.pow_const 2)).log

public lemma level (a : ℂ) (h : 0 < t) (q : 0 < x) :
    {z | x < loss t a z} ⊆ ball a (Real.sqrt (t*Real.exp (-x))) := by
  intro z e
  have y := (lt_max_iff.mp e).resolve_left q.not_gt
  have b : ‖z-a‖ ≠ 0 := by
    intro b
    simp only [b,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      div_zero,Real.log_zero] at y
    exact q.not_gt y
  have m := sq_pos_of_ne_zero b
  have r := (lt_div_iff₀ m).mp ((Real.lt_log_iff_exp_lt (div_pos h m)).mp y)
  rw [mem_ball,dist_eq_norm,Real.lt_sqrt (norm_nonneg _),
    Real.exp_neg,← div_eq_mul_inv,lt_div_iff₀ (Real.exp_pos _),mul_comm]
  exact r

public lemma distribution (a : ℂ) (h : 0 < t) (q : 0 < x) :
    volume {z | x < loss t a z} ≤ ENNReal.ofReal (π*t*Real.exp (-x)) := by
  refine (measure_mono (level a h q)).trans_eq ?_
  rw [Complex.volume_ball,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity),mul_assoc π,mul_comm π,
    ENNReal.ofReal_mul (show 0 ≤ t*Real.exp (-x) by positivity),
    ENNReal.coe_nnreal_eq NNReal.pi]
  rfl
end Concentration
end Inversion
end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
