module

public import MandelbrotArea.RadialSumPackedPolynomial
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
/-!
# Uniformly dominated series under the common average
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


namespace Fold
variable {Q K B₀ E J T₀ : ℝ} {v' : Turn}
variable {e : Edge} {h g₀ : ℂ → ℂ}

namespace Average
variable {A₀ B₁ : ℝ} {i₀ : ι}

public lemma subtract (a : Scale s) (h : ContinuousOn f (closedBall 0 1))
    (l : ContinuousOn g (closedBall 0 1)) :
    evaluate s (fun z ↦ f z - g z) = evaluate s f - evaluate s g := by
  have A := add a h (show ContinuousOn (fun z ↦ (-1:ℂ)*g z) (closedBall 0 1) from
    continuousOn_const.mul l)
  rw [mul] at A
  simpa only [neg_one_mul,sub_eq_add_neg] using A

public lemma remainder_bound {u : ι → ℂ} {w : ι → ℝ} {a : ℂ}
    (h : HasSum u a) (q : Summable w) (b : ∀ x, ‖u x‖ ≤ w x) (I : Finset ι) :
    ‖a - ∑ x ∈ I, u x‖ ≤ (∑' x, w x) - ∑ x ∈ I, w x := by
  rw [← h.tsum_eq,← h.summable.sum_add_tsum_compl (s:=I),
    ← q.sum_add_tsum_compl (s:=I),add_sub_cancel_left,add_sub_cancel_left]
  exact (majorize (q.subtype _).hasSum (fun x ↦ b x)).2

public theorem interchange (a : Scale s) {Y : ι → ℂ → ℂ} {w : ι → ℝ}
    (h : ContinuousOn f (closedBall 0 1)) (l : ∀ i, ContinuousOn (Y i) (closedBall 0 1))
    (d : ∀ z ∈ ball (0:ℂ) 1, HasSum (fun i ↦ Y i z) (f z))
    (q : Summable w) (b : ∀ i, ∀ z ∈ ball (0:ℂ) 1, ‖Y i z‖ ≤ w i) :
    HasSum (fun i ↦ evaluate s (Y i)) (evaluate s f) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have A : Tendsto (fun I : Finset ι ↦ alpha * (((∑' x, w x) - ∑ x ∈ I, w x)*π))
      atTop (𝓝 0) := by
    have Z : Tendsto (fun I : Finset ι ↦ ∑ i ∈ I, w i) atTop (𝓝 (∑' i, w i)) := q.hasSum
    simpa using ((Z.const_sub (∑' i, w i)).mul_const π).const_mul alpha
  refine squeeze_zero (fun _ ↦ norm_nonneg _) ?_ A
  intro I
  rw [norm_sub_rev,← sum a I Y (fun i _ ↦ l i),
    ← subtract a h (continuousOn_finsetSum I (fun i _ ↦ l i))]
  apply (control a ?_).2
  exact fun z m ↦ remainder_bound (d z m) q (fun i ↦ b i z m) I

end Average
end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
