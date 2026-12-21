module

public import MandelbrotArea.RadialSumHeightPool
public import MandelbrotArea.RadialSumQuadraticSecondDifference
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
# An evaluation point for the Poisson kernel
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

@[expose] public def pole (u : ℝ) (z : ℂ) := 1-(u:ℂ)*z

public lemma pole_ne (a : 0 ≤ u) (b : u ≤ 1) (m : z ∈ ball (0:ℂ) 1) :
    pole u z ≠ 0 := by
  have y : ‖(u:ℂ)*z‖ < 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg a]
    exact (mul_le_of_le_one_left (norm_nonneg _) b).trans_lt (mem_ball_zero_iff.mp m)
  exact sub_ne_zero.mpr fun h ↦ y.ne (by rw [← h,norm_one])

@[expose] public def primitive (g : ℂ → ℂ) (u : ℝ) (z : ℂ) := g z/pole u z

public lemma analytic_primitive (h : AnalyticOnNhd ℂ g (ball 0 1))
    (a : 0 ≤ u) (b : u ≤ 1) : AnalyticOnNhd ℂ (primitive g u) (ball 0 1) :=
  fun _ m ↦ (h _ m).div (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
    (pole_ne a b m)

/-- Evaluation at u r² puts the Poisson denominator in the same form as
the squared pole used to generate the discounted coefficient sums. -/
public lemma pole_kernel (a : 0 < r) (p : 0 ≤ u) (y : ‖z‖ = r) :
    (‖z-(0:ℂ)‖^2-‖((u*r^2:ℝ):ℂ)-0‖^2)/‖(z-0)-(((u*r^2:ℝ):ℂ)-0)‖^2 =
      (1-u^2*r^2)/‖pole u z‖^2 := by
  have h : z-((u*r^2:ℝ):ℂ) = z * conj (pole u z) := by
    rw [pole,map_sub,map_one,map_mul,Complex.conj_ofReal,Complex.ofReal_mul,
      ← y,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    ring
  rw [sub_zero,sub_zero,h,norm_mul,Complex.norm_conj,y,Complex.norm_real,
    Real.norm_of_nonneg (by positivity),mul_pow r]
  rw [show r^2 - (u*r^2)^2 = r^2*(1-u^2*r^2) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 a.ne')]

public lemma sample (a : 0 < r) (b : r < 1) (p : 0 ≤ u) (l : u ≤ 1) :
    ((u*r^2:ℝ):ℂ) ∈ ball (0:ℂ) r := by
  rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (sq_nonneg _) l).trans_lt (by nlinarith only [mul_pos a (sub_pos.mpr b)])

end Prefix
end Spread
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
