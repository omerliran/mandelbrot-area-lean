module

public import MandelbrotArea.RadialSumInversionConcentrationFactor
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

/-!
# Leading coefficient and point evaluation estimates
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

public theorem leading (h : 0 < t) (m : π*t ≤ volume.real S)
    (s : S ⊆ closedBall (0:ℂ) 1) (b : MeasurableSet S) (P : Polynomial ℂ) :
    volume.real S * (‖P.leadingCoeff‖^2 * (t*Real.exp (-1))^P.natDegree) ≤
      ∫ z in S, ‖value P z‖^2 := by
  have r := factors h m s b P (fun _ ↦ t) (fun _ ↦ h.le)
    (fun _ _ _ e ↦ distance h e)
  rw [List.map_const',List.prod_replicate,length,mul_assoc,← mul_pow] at r
  exact r

@[expose] public def ratio (t : ℝ) := t/(2+Real.sqrt t)^2*Real.exp (-1)

public lemma values (w : ℂ) (l : List ℂ) :
    (l.map (fun a ↦ ‖w-a‖^2)).prod = ‖(l.map (fun a ↦ w-a)).prod‖^2 := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.prod_cons,norm_mul,mul_pow,ih]

public theorem pointwise (h : 0 < t) (m : π*t ≤ volume.real S)
    (s : S ⊆ closedBall (0:ℂ) 1) (b : MeasurableSet S) (P : Polynomial ℂ)
    (y : w ∈ closedBall (0:ℂ) 1) :
    volume.real S * (‖value P w‖^2 * ratio t ^ P.natDegree) ≤
      ∫ z in S, ‖value P z‖^2 := by
  have r := factors h m s b P (fun a ↦ ‖w-a‖^2*(t/(2+Real.sqrt t)^2))
    (fun _ ↦ by positivity)
    (fun _ i _ e ↦ compare h e (by simpa using s i) (by simpa using y))
  rw [List.prod_map_mul,values,List.map_const',List.prod_replicate,length,
    ← mul_assoc (‖P.leadingCoeff‖^2),← factor,mul_assoc,← mul_pow] at r
  exact r
end Concentration
end Inversion
end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
