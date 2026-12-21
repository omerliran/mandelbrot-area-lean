module

public import MandelbrotArea.RadialSumInversionInner
public import MandelbrotArea.RadialSumInversionPowers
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

/-!
# Rational exterior and algebraic interior rows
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

/-- The exterior coefficient after division by π. -/
@[expose] public def rational (k j : ℕ) : ℚ :=
  (j+1)*(powers (k+1) (j+1)/(k+1))^2

public theorem from_outer (k j : ℕ) :
    entry (testPower k) (.inl j) = π*(rational k j:ℝ) := by
  change term (pull outer (testPower k)) j = _
  rw [term,entry_coeff,norm_div,norm_mul,Complex.norm_ratCast,
    show ‖(j:ℂ)+1‖ = (j:ℝ)+1 by
      simpa using Complex.norm_natCast (j+1),
    show ‖(k:ℂ)+1‖ = (k:ℝ)+1 by
      simpa using Complex.norm_natCast (k+1),div_pow,mul_pow,sq_abs,rational]
  push_cast
  field_simp

public lemma summable_outer (k : ℕ) :
    Summable (fun j ↦ π*(rational k j:ℝ)) := by
  have p := (series (power_analytic k)).summable.comp_injective
    (Sum.inl_injective (β:=Other × ℕ))
  exact p.congr fun j ↦ from_outer k j

public lemma combined (k : ℕ) :
    (∑' x, entry (testPower k) x) =
      (∑' j, π*(rational k j:ℝ)) + 16*moment (k+2) := by
  have p := (series (power_analytic k)).summable
  rw [Summable.tsum_sum (p.comp_injective Sum.inl_injective)
    (p.comp_injective Sum.inr_injective)]
  apply congrArg₂ (· + ·)
  · exact tsum_congr (from_outer k)
  exact (tsum_congr (fun x : Other × ℕ ↦ from_inner x.1 k x.2)).trans
    ((total (k+2)).mul_left 16).tsum_eq

public theorem inverse_criterion (k : ℕ) :
    (∑' j, π*(rational k j:ℝ)) + 16*moment (k+2) = π/(k+1) ↔ volume exceptional = 0 := by
  rw [← combined,← saturation]
  exact ⟨fun h ↦ h ▸ (series (power_analytic k)).summable.hasSum,HasSum.tsum_eq⟩
end Inversion
end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
