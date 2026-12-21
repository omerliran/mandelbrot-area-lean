module

public import MandelbrotArea.RadialSumInversionConcentrationResidual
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
# A single set of rows for all polynomials of any prescribed degree bound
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

public lemma trace_limit (n : ℕ) {f : ℕ → Finset Index → ℝ} {a : ℕ → ℝ}
    (h : ∀ k, Tendsto (f k) atTop (𝓝 (a k))) :
    Tendsto (fun J ↦ trace n (fun k ↦ f k J)) atTop (𝓝 (trace n a)) :=
  tendsto_finsetSum _ (fun k _ ↦ tendsto_const_nhds.mul (h k))

@[expose] public def missing (n : ℕ) (J : Finset Index) :=
  trace n (fun k ↦ gap (basis k) J)

public theorem uniform (d : P₁.natDegree ≤ n) (J : Finset Index) :
    gap P₁ J ≤ total P₁ * missing n J := by
  have y := trace_limit n (f:=fun k I ↦ gap (basis k) J - gap (basis k) I)
    (a:=fun k ↦ gap (basis k) J - residue (basis k))
    (fun k ↦ tendsto_const_nhds.sub (limiting _))
  have e := le_of_tendsto_of_tendsto
    ((tendsto_const_nhds (x:=gap P₁ J)).sub (limiting P₁))
    ((tendsto_const_nhds (x:=total P₁)).mul y)
    ((eventually_ge_atTop J).mono (fun _ h ↦ increments d h))
  have b := residual_bound d
  simp only [missing,trace,mul_sub,Finset.sum_sub_distrib] at e b ⊢
  linarith only [e,b]

public theorem simultaneous (p : volume exceptional = 0) (n : ℕ) {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ J in atTop, ∀ P : Polynomial ℂ, P ≠ 0 → P.natDegree ≤ n →
      gap P J < ε * total P := by
  have q : Tendsto (missing n) atTop (𝓝 0) := by
    have v := trace_limit n (f:=fun k ↦ gap (basis k)) (a:=fun _ ↦ 0)
      (fun k ↦ converge p _)
    unfold missing
    simpa only [show trace n (fun _ ↦ 0) = 0 by simp [trace]] using v
  filter_upwards [q.eventually_lt_const h] with J y P u d
  rw [mul_comm ε]
  exact (uniform d J).trans_lt (mul_lt_mul_of_pos_left y (total_pos u))
end Concentration
end Inversion
end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
