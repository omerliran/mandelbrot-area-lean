module

public import MandelbrotArea.RadialSumInversionLedger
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
# All iterated differences have positive integral formulas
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

/-- Iterated differences, always subtracting the next value. -/
@[expose] public def delta (p : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => p
  | n+1 => fun k ↦ delta p n k - delta p n (k+1)

@[expose] public def slice (p : ℕ → ℝ) (n : ℕ) :=
  ((n:ℝ)+1)*delta p n 0

@[expose] public def kernel (n k : ℕ) (c : ℂ) :=
  weight c^k*(1-weight c)^n

public lemma kernel_step (n k : ℕ) :
    kernel (n+1) k = fun c ↦ kernel n k c-kernel n (k+1) c := by
  funext c
  simp only [kernel,pow_succ]
  ring

public lemma kernel_integrable (h : Region E) (n k : ℕ) :
    IntegrableOn (kernel n k) E := by
  induction n generalizing k with
  | zero => unfold kernel; simpa only [pow_zero,mul_one] using h.integrable k
  | succ n ih =>
    rw [kernel_step]
    exact (ih k).sub (ih (k+1))

public theorem positive_difference (h : Region E) (n k : ℕ) :
    delta (data E) n k = ∫ c in E, kernel n (k+2) c := by
  induction n generalizing k with
  | zero => simp [delta,kernel,data]
  | succ n ih =>
    simp only [delta,ih]
    rw [kernel_step,integral_sub (kernel_integrable h _ _)
      (kernel_integrable h _ _)]

public lemma slice_nonneg (h : Region E) (n : ℕ) : 0 ≤ slice (data E) n := by
  rw [slice,positive_difference h]
  apply mul_nonneg (by positivity)
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem h.measurable] with c p
  exact mul_nonneg (power_nonneg _ _) (pow_nonneg (sub_nonneg.mpr (h.bounds p).2) _)
end Inversion
end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
