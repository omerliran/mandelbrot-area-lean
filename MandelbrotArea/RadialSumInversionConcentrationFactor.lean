module

public import MandelbrotArea.RadialSumInversionConcentrationMean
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
# An area inequality from all the roots of a polynomial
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

@[expose] public def value (P : Polynomial ℂ) (z : ℂ) := P.eval z

public lemma regular (P : Polynomial ℂ) :
    AnalyticOnNhd ℂ (value P) (closedBall 0 1) :=
  (AnalyticOnNhd.eval_polynomial P).mono (subset_univ _)

public lemma factor (P : Polynomial ℂ) (z : ℂ) :
    ‖value P z‖^2 = ‖P.leadingCoeff‖^2 *
      ‖(P.roots.toList.map (fun a ↦ z-a)).prod‖^2 := by
  rw [value,Multiset.prod_map_toList,(IsAlgClosed.splits P).eval_eq_prod_roots z,
    norm_mul,mul_pow]

public lemma length (P : Polynomial ℂ) : P.roots.toList.length = P.natDegree := by
  rw [Multiset.length_toList,(IsAlgClosed.splits P).natDegree_eq_card_roots]

public lemma energy (P : Polynomial ℂ) (s : S ⊆ closedBall (0:ℂ) 1) :
    IntegrableOn (fun z ↦ ‖value P z‖^2) S :=
  (((regular P).continuousOn.norm.pow 2).integrableOn_compact
    (isCompact_closedBall _ _)).mono_set s

public theorem factors (h : 0 < t) (m : π*t ≤ volume.real S)
    (s : S ⊆ closedBall (0:ℂ) 1) (b : MeasurableSet S)
    (P : Polynomial ℂ) (v : ℂ → ℝ) (p : ∀ a, 0 ≤ v a)
    (q : ∀ z ∈ S, ∀ a, z ≠ a → v a * Real.exp (-loss t a z) ≤ ‖z-a‖^2) :
    volume.real S * (‖P.leadingCoeff‖^2 * (P.roots.toList.map v).prod *
      Real.exp (-1)^P.natDegree) ≤ ∫ z in S, ‖value P z‖^2 := by
  rw [← length P]
  have d : 0 ≤ (P.roots.toList.map v).prod := by
    apply List.prod_nonneg
    intro y i
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp i
    exact p a
  refine mean h m ((measure_mono s).trans_lt measure_closedBall_lt_top).ne _
    (mul_nonneg (sq_nonneg _) d) (energy P s) ?_
  filter_upwards [avoid P.roots.toList S,ae_restrict_mem b] with z e i
  rw [factor,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (product _ v p (fun a d ↦ q z i a (e a d))) (sq_nonneg _)
end Concentration
end Inversion
end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
