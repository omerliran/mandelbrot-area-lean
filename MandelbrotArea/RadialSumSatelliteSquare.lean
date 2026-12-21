module

public import MandelbrotArea.RadialSumSatelliteVariation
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

/-!
# Cubic decay for the full weighted squared error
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

namespace High
variable {Q K B₀ E J T₀ : ℝ} {v' : Turn}

public theorem model_series (g : Ready U Q δ M) :
    Summable (fun e : Above Q × ℕ ↦ mode (model U e.1.val) e.2) ∧
      (∑' e : Above Q × ℕ, mode (model U e.1.val) e.2) ≤ 2*M^2*span U Q := by
  obtain ⟨a,b⟩ := series g (F:=fun i ↦ model U i.val) (C:=M)
    (fun i ↦ model_analytic U i.val) (fun i z l ↦ model_bound g.toBoundedCollar i.val l)
  exact ⟨a,b.trans_eq (by ring)⟩

public theorem error_series (g : Ready U Q δ M) :
    Summable (fun e : Above Q × ℕ ↦ mode (error U e.1.val) e.2) ∧
      (∑' e : Above Q × ℕ, mode (error U e.1.val) e.2) ≤ 32*M^2*span U Q^3 := by
  obtain ⟨a,b⟩ := series g (F:=fun i ↦ error U i.val) (fun i ↦ error_analytic U i.val)
    (fun i _ l ↦ error_bound g i l)
  exact ⟨a,b.trans_eq (by ring)⟩

/-- The complete weighted squared coefficient difference at relative orders at least Q. -/
public theorem square (g : Ready U Q δ M) :
    Summable (fun e : Above Q × ℕ ↦ (e.2:ℝ) * Reciprocal.error U e.1.val e.2) ∧
    (∑' e : Above Q × ℕ, (e.2:ℝ) * Reciprocal.error U e.1.val e.2)
      ≤ 32*π*M^2*span U Q^3 := by
  have k : (fun e : Above Q × ℕ ↦ (e.2:ℝ) * Reciprocal.error U e.1.val e.2) =
      fun e ↦ π * mode (error U e.1.val) e.2 := by
    ext e
    rw [Reciprocal.error,mode,error_coeff]
    ring
  obtain ⟨a,b⟩ := error_series g
  rw [k,tsum_mul_left]
  exact ⟨a.mul_left _,(mul_le_mul_of_nonneg_left b Real.pi_pos.le).trans_eq (by ring)⟩

end High
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
