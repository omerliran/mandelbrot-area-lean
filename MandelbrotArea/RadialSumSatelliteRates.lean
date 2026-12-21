module

public import MandelbrotArea.RadialSumSatelliteArea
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
# All-order rates for every fixed parent component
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

/-- Unconditional tail rates at any fixed parent. The constants
depend only on the parent. All orders and all Taylor modes in the
indicated tail are included. -/
public theorem rates (U : ↑components) :
    ∃ A B C : ℝ, 0 < A ∧ 0 < B ∧ 0 < C ∧ ∀ᶠ Q : ℝ in atTop,
      (∑' e : Above Q × ℕ, (e.2:ℝ)*Reciprocal.error U e.1.val e.2) ≤ A/Q^3 ∧
      (∑' e : Above Q × ℕ, |correction U e.1.val e.2|) ≤ B/Q^2 ∧
      |tail U Q-prediction U Q| ≤ B/Q^2 ∧
      prediction U Q ≤ C/Q ∧ tail U Q ≤ C/Q + B/Q^2 := by
  obtain ⟨δ,M,g⟩ := bounded_collar U
  let D := 2*Renorm.Packing.cap (period U)
  have k : 0 < D := mul_pos (by norm_num) (Renorm.Packing.cap_pos (period_pos _))
  have b := g.positive
  refine ⟨32*π*M^2*D^3,66*π*M^2*D^2,2*π*M^2*D,by positivity,by positivity,by positivity,?_⟩
  filter_upwards [ready g] with Q h
  have e (n : ℕ) (r : ℝ) : r*D^n/Q^n = r*span U Q^n := by
    change r*D^n/Q^n = r*(D/Q)^n
    rw [div_pow,mul_div_assoc]
  rw [e 3,e 2,show 2*π*M^2*D/Q = 2*π*M^2*span U Q from mul_div_assoc _ _ _]
  exact ⟨(square h).2,(absolute h).2,area_bound h,(projected_bound h).2,area_upper h⟩

end High
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
