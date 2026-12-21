module

public import MandelbrotArea.RadialSumInversionConcentrationAlgebraic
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
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A nullity test with finite data and freely varying degree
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

public theorem converge (p : volume exceptional = 0) (P : Polynomial ℂ) :
    Tendsto (gap P) atTop (𝓝 0) := by
  have y := series (regular P)
  have q : portion (value P) exceptional = 0 := by
    rw [portion,Measure.restrict_eq_zero.mpr p,lintegral_zero_measure]
  rw [q,ENNReal.toReal_zero,sub_zero,norm_eq] at y
  have b := y.mul_left π⁻¹
  rw [inv_mul_cancel_left₀ Real.pi_ne_zero] at b
  have a : HasSum (contribution P) (total P) := b.congr_fun fun i ↦ by
    rw [entry_eq,inv_mul_cancel_left₀ Real.pi_ne_zero]
  have h : Tendsto (fun J ↦ ∑ i ∈ J, contribution P i) atTop (𝓝 (total P)) := a
  unfold gap
  simpa only [sub_self] using tendsto_const_nhds (x:=total P) |>.sub h

public theorem limit_test :
    (∀ t : ℝ, 0 < t → t ≤ 1 → ∃ P : Polynomial ℂ, ∃ J : Finset Index,
      gap P J < t*(t/27)^P.natDegree*total P) ↔ volume exceptional = 0 := by
  constructor
  · intro q
    by_contra a
    let m := volume.real exceptional
    have p : 0 < m := ENNReal.toReal_pos a residual.finite
    let t := min (m/(1296*π)) 1
    have pos : 0 < t := by unfold t; positivity
    obtain ⟨P,J,d⟩ := q t pos (min_le_right _ _)
    have s := (le_div_iff₀ (show 0 < 1296*π by positivity)).mp
      (show t ≤ m/(1296*π) from min_le_left _ _)
    exact (certificate P J pos (min_le_right _ _) d).not_ge
      ((mul_comm _ _).le.trans s)
  intro p t h _
  refine ⟨1,?_⟩
  have d := total_pos (P₁:=(1:Polynomial ℂ)) one_ne_zero
  exact ((converge p 1).eventually_lt_const (by positivity)).exists
end Concentration
end Inversion
end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
