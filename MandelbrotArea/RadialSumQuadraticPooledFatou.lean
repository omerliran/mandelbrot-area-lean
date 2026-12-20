module

public import MandelbrotArea.RadialSumQuadraticProfileMean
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

/-!
# A one-sided single-function test for summability of the root curvatures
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

public lemma response_limit (U : ↑components) (v : Turn) :
    Tendsto (response U v) (𝓝 1) (𝓝 (forcedTerm U v)) := by
  rw [← response_root]
  exact (response_analytic U v).1.continuousAt

/-- A one-sided bound along any approach suffices. The test does
not assume existence of an endpoint value for the pooled series. -/
public theorem pooled_fatou {ι : Type*} {l : Filter ι} {x : ι → ℂ}
    (e : Tendsto x l (𝓝 1))
    (h : ∃ᶠ i in l, x i ∈ ball (0:ℂ) 1 ∧ (pooled U (x i)).re ≤ B) :
    Summable (totalBend U) ∧ (∑' v, totalBend U v) ≤ B := by
  have W (S : Finset Turn) : (∑ v ∈ S, totalBend U v) ≤ B := by
    have F (v : Turn) : Tendsto (fun i ↦ (response U v (x i)).re) l (𝓝 (totalBend U v)) := by
      rw [← forced_real]
      exact Complex.continuous_re.continuousAt.tendsto.comp ((response_limit U v).comp e)
    exact le_of_tendsto_of_tendsto_of_frequently
      (tendsto_finsetSum S (fun v _ ↦ F v)) tendsto_const_nhds
      (h.mono fun _ q ↦ (pooled_lower U q.1 S).trans q.2)
  have P : 0 ≤ totalBend U := by
    intro v
    rw [Pi.zero_apply,← forced_real,forcedTerm,Complex.re_mul_ofReal]
    exact mul_nonneg (invariant_nonnegative ..) (sq_nonneg _)
  have S := summable_of_sum_le P W
  exact ⟨S,S.tsum_le_of_sum_le W⟩

public theorem pooled_curvature {ι : Type*} {l : Filter ι} {x : ι → ℂ}
    (e : Tendsto x l (𝓝 1))
    (h : ∃ᶠ i in l, x i ∈ ball (0:ℂ) 1 ∧ (pooled U (x i)).re ≤ B) :
    Summable fun v : Turn ↦ pairing (target (U,v)) 1 := by
  exact ((pooled_fatou e h).1.sub (inherited_summable U)).congr
    (by intro v; simp [totalBend])

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
