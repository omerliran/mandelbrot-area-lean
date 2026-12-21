module

public import MandelbrotArea.RadialSumContactPoisson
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
import all Ray.Koebe.DiskArea

import Mathlib.Analysis.Complex.Poisson
/-!
# Discounted coefficient energy up to the boundary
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

namespace Spread
variable {Q K B₀ E J T₀ : ℝ} {v' : Turn}

variable {e : Edge} {h g₀ : ℂ → ℂ}

namespace Prefix
variable {u : ℝ}

/-- This estimate is uniform over finite sets of Taylor indices. -/
public lemma inside (h : AnalyticOnNhd ℂ f (ball 0 1)) (v : AnalyticOnNhd ℂ g (ball 0 1))
    (d : ∀ z ∈ ball (0:ℂ) 1, ‖g z‖^2 ≤ (f z).re)
    (a : 0 < r) (b : r < 1) (p : 0 ≤ u) (l : u ≤ 1) (K : Finset ℕ) :
    (1-u^2*r^2)*(∑ j ∈ K, ‖coeff (primitive g u) j‖^2*r^(2*j)) ≤ (f (u*r^2:ℝ)).re := by
  have c := DiskArea.hasSum_circle (analytic_primitive v p l) a.le b
  have w := (c.summable.sum_le_tsum K (fun _ _ ↦ by positivity)).trans_eq c.tsum_eq
  have m : 0 ≤ 1-u^2*r^2 := by
    rw [← mul_pow]
    nlinarith only [mul_nonneg p a.le,(mul_le_of_le_one_left a.le l).trans b.le]
  have y := (mul_le_mul_of_nonneg_left w m).trans (mean_le h v d a b p l)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*π)
  rw [mul_left_comm,Finset.mul_sum]
  simpa only [DiskArea.coeff,coeff,mul_assoc] using y

public lemma fixed (h : AnalyticOnNhd ℂ f (ball 0 1)) (v : AnalyticOnNhd ℂ g (ball 0 1))
    (d : ∀ z ∈ ball (0:ℂ) 1, ‖g z‖^2 ≤ (f z).re)
    (p : 0 ≤ u) (l : u < 1) (K : Finset ℕ) :
    (∑ j ∈ K, ‖coeff (primitive g u) j‖^2) ≤ (f u).re/(1-u^2) := by
  rw [le_div_iff₀ (by nlinarith only [p,l] : 0 < 1-u^2),mul_comm]
  have c : ContinuousAt f (↑(u:ℝ)) := (h _ (mem_ball_zero_iff.mpr (by
    rw [Complex.norm_real,Real.norm_of_nonneg p]
    exact l))).continuousAt
  have y : ContinuousAt (fun r : ℝ ↦ (f (u*r^2:ℝ)).re) 1 := by
    have m : ContinuousAt f (↑(u*(1:ℝ)^2)) := by simpa using c
    have b₀ : ContinuousAt (fun r : ℝ ↦ ((u*r^2:ℝ):ℂ)) 1 := by fun_prop
    have n := m.comp (f:=fun r : ℝ ↦ ((u*r^2:ℝ):ℂ)) b₀
    exact Complex.continuous_re.continuousAt.comp n
  have x : ContinuousAt (fun r : ℝ ↦
      (1-u^2*r^2)*(∑ j ∈ K, ‖coeff (primitive g u) j‖^2*r^(2*j))) 1 := by fun_prop
  have w := le_of_tendsto_of_tendsto (x.continuousWithinAt (s:=Iio 1))
    (y.continuousWithinAt (s:=Iio 1)) (by
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (lt_mem_nhds one_pos)]
        with r r1 r0
      exact inside h v d r0 r1 p l.le K)
  simpa only [one_pow,mul_one] using w

end Prefix
end Spread
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
