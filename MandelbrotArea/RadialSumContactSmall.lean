module

public import MandelbrotArea.RadialSumContactTail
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
# Summability over every direct child and every cutoff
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

public lemma elementary (h : z ∈ ball (0:ℂ) 1) :
    ‖z-1‖^2 ≤ 2*(1-z).re := by
  have b := mem_ball_zero_iff.mp h
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_one,
    map_one,mul_one,Complex.normSq_eq_norm_sq,Complex.sub_re,Complex.one_re]
  nlinarith only [b,norm_nonneg z]

public lemma each (V : ↑components) : Summable (fun n ↦ ‖remainder V n‖^2) := by
  obtain ⟨δ,M,c⟩ := bounded_collar V
  have b (z : ℂ) (h : ‖z‖ ≤ 1) : z ∈ closedBall (0:ℂ) (1+δ) :=
    mem_closedBall_zero_iff.mpr (h.trans (le_add_of_nonneg_right c.pos.le))
  let F := fun z : ℂ ↦ (((M^2*2:ℝ):ℂ))*(1-z)
  have a (z : ℂ) : AnalyticAt ℂ F z :=
    analyticAt_const.mul (analyticAt_const.sub analyticAt_id)
  have v : AnalyticOnNhd ℂ (offset V) (ball 0 1) :=
    fun _ h ↦ (at_circle _ (mem_ball_zero_iff.mp h).le).sub analyticAt_const
  have d (z : ℂ) (h : z ∈ ball (0:ℂ) 1) : ‖offset V z‖^2 ≤ (F z).re := by
    have y := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun _ t ↦ (c.analytic _ t).differentiableAt) c.slope (convex_closedBall _ _)
      (b 1 norm_one.le) (b z (mem_ball_zero_iff.mp h).le)
    apply (pow_le_pow_left₀ (norm_nonneg _) y 2).trans
    rw [mul_pow,show F z = _ from rfl,Complex.re_ofReal_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (elementary h) (sq_nonneg _)
  have t := (total (f:=F) (fun _ _ ↦ a _) v d (a 1) (by simp [F])).1
  simpa only [remainder_eq] using t

public theorem family (U : ↑components) :
    Summable (fun x : Turn × ℕ ↦ ‖remainder (target (U,x.1)) x.2‖^2) := by
  obtain ⟨δ,M,a⟩ := bounded_collar U
  obtain ⟨Q,h⟩ := (High.ready a).exists
  have b := (discount_sum (show 3 ≤ 3 by decide)).mul_left
    ((2*M)^2*Renorm.Packing.constant*period U/2)
  apply (summable_prod_of_nonneg (f:=fun x : Turn × ℕ ↦ ‖remainder (target (U,x.1)) x.2‖^2)
    (fun _ ↦ sq_nonneg _)).mpr
  refine ⟨fun v ↦ each (target (U,v)),Summable.of_norm_bounded_eventually
    (f:=fun v : Turn ↦ ∑' j, ‖remainder (target (U,v)) j‖^2) b.summable ?_⟩
  filter_upwards [order_limit.eventually (eventually_ge_atTop Q)] with v l
  change Q ≤ (orderOf v.val:ℝ) at l
  rw [Real.norm_of_nonneg (tsum_nonneg (fun _ ↦ sq_nonneg _))]
  exact (remainders (v:=v) h l).2

end Prefix
end Spread
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
