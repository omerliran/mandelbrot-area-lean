module

public import MandelbrotArea.RadialSumWindowVariation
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
# Summability of every complex covariance over all parents and angles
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

/-- The covariance contribution of one chart in one pair of modes. -/
@[expose] public def pair (x : ℕ × ℕ) (U : ↑components) :=
  modes U x.1*conj (modes U x.2)

public lemma pair_sum (x : ℕ × ℕ) : Summable (pair x) := by
  apply Summable.of_norm_bounded
    ((component_total.summable.mul_left (((x.1:ℝ)+(x.2:ℝ)+2)/2)).div_const π)
  intro U
  rw [pair,norm_mul,Complex.norm_conj,le_div_iff₀ Real.pi_pos,mul_comm]
  exact product_bound _ _ _

public lemma term_sum (s : ℝ) (x : ℕ × ℕ) :
    Summable (fun U ↦ term s U x) :=
  (pair_sum x).mul_right (entry s x.1 x.2)

public lemma incoming_sum (a : Scale s) (x : ℕ × ℕ) :
    Summable (fun e ↦ incoming s e x) := by
  have H := (entry_equation a x.1 x.2).summable
  apply (summable_mul_of_summable_norm (pair_sum x).norm H.norm).congr
  intro e
  rw [incoming,pair,mul_left_comm]

public lemma before_sum (a : Scale s) (x : ℕ × ℕ) :
    Summable (fun U ↦ before s U x) := by
  apply (Affine.distinct.summable_iff (f:=fun U ↦ before s U x) ?_).mp
  · apply (incoming_sum a x).congr
    intro e
    rw [comp_apply,before,Affine.distinct.extend_apply]
  · intro U m
    rw [before,Function.extend_apply' _ _ _ m]
    rfl

public theorem delta_cell (a : Scale s) (x : ℕ × ℕ) :
    Summable (fun U ↦ delta s U x) := (term_sum _ _).sub (before_sum a x)
end Windows

end Average
end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
