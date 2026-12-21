module

public import MandelbrotArea.RadialSumSatelliteScalar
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
# Absolute area control across all high-order satellite coefficients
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

public lemma combine {f g h : ι → ℝ} (q : 0 < t) (r : ∀ i, 0 ≤ f i)
    (k : Summable g ∧ ∑' i, g i ≤ 32*M^2*t^3)
    (l : Summable h ∧ ∑' i, h i ≤ 2*M^2*t)
    (u : ∀ i, t*f i ≤ π*(2*g i+t^2*h i)) :
    Summable f ∧ ∑' i, f i ≤ 66*π*M^2*t^2 := by
  have a := k.1.mul_left 2
  have b := l.1.mul_left (t^2)
  have d := (a.add b).mul_left π
  have j := Summable.of_nonneg_of_le (fun i ↦ mul_nonneg q.le (r i)) u d
  have v := j.tsum_le_tsum u d
  rw [tsum_mul_left,tsum_mul_left,a.tsum_add b,tsum_mul_left,tsum_mul_left] at v
  refine ⟨(j.mul_left t⁻¹).congr fun i ↦ inv_mul_cancel_left₀ q.ne' _,?_⟩
  apply le_of_mul_le_mul_left _ q
  apply v.trans
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left k.2 (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left l.2 (sq_nonneg _))) Real.pi_pos.le)
  exact le_of_eq (by ring)

/-- Absolute area discrepancy with the weight j and all Taylor orders,
summed across every high-order child of a fixed parent. -/
public theorem absolute (g : Ready U Q δ M) :
    Summable (fun e : Above Q × ℕ ↦ |correction U e.1.val e.2|) ∧
    (∑' e : Above Q × ℕ, |correction U e.1.val e.2|) ≤ 66*π*M^2*span U Q^2 :=
  combine (span_pos U g.cutoff) (fun _ ↦ abs_nonneg _)
    (error_series g) (model_series g)
    (fun e ↦ weighted U e.1.val e.2 (span_pos U g.cutoff).le g.small)

end High
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
