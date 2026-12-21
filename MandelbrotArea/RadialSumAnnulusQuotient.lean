module

public import MandelbrotArea.RadialSumAnnulusEndpoint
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

import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Complex.HasPrimitives
/-!
# Computing the Taylor rows by formal division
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

/-- Formal division at a nonzero constant coefficient. The definition
is finite at each index and uses only field operations. -/
@[expose] public def quotient (D F : ℕ → ℂ) (n : ℕ) : ℂ :=
  (F n - ∑ i ∈ Finset.range n, if i < n then quotient D F i * D (n-i) else 0) / D 0
termination_by n
decreasing_by assumption

public lemma quotient_eq {d : ℂ → ℂ} (a : AnalyticAt ℂ d 0) (b : AnalyticAt ℂ g 0)
    (e : d 0 ≠ 0) (h : (fun z ↦ g z*d z) =ᶠ[𝓝 0] f) :
    quotient (coeff d) (coeff f) = coeff g := by
  have u : coeff d 0 ≠ 0 := by simpa [coeff] using e
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have w := coeff_congr h n
    rw [coeff_mul b a,Finset.sum_range_succ,tsub_self] at w
    rw [quotient,div_eq_iff u]
    have t : (∑ i ∈ Finset.range n, if i < n then
        quotient (coeff d) (coeff f) i * coeff d (n-i) else 0) =
        ∑ i ∈ Finset.range n, coeff g i * coeff d (n-i) :=
      Finset.sum_congr rfl (fun i v ↦ by rw [ite_eq_left (Finset.mem_range.mp v),ih _ (Finset.mem_range.mp v)])
    rw [t,← w]
    ring

@[expose] public def denominator (u : ℕ → ℂ) (j : ℕ) :=
  4*(u j + if j = 0 then 1 else 0)

@[expose] public def solve (u : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0 => fun j ↦ ((j:ℂ)+1)*u (j+1)
  | k+1 => quotient (denominator u) (solve u k)

public theorem denominator_eq (a : AnalyticAt ℂ g 0) :
    denominator (coeff g) = coeff (fun z ↦ scale (g z)) := by
  have b : AnalyticAt ℂ (fun z ↦ g z+1) 0 := a.add analyticAt_const
  funext j
  rw [denominator,show (fun z ↦ scale (g z)) = (fun z ↦ 4*(g z+1)) from rfl,
    coefficient_scale b,coeff_add a analyticAt_const]
  have t : coeff (fun _ : ℂ ↦ 1) j = if j = 0 then 1 else 0 := by
    rw [coeff,iteratedDeriv_const]
    split <;> simp_all
  rw [t]

end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
