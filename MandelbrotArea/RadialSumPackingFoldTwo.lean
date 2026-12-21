module

public import MandelbrotArea.RadialSumPackingFoldOrder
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
# The period-two disk contributes a strict gain at every depth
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

public lemma cardioid_in (l : z ∈ ball (0:ℂ) 1) :
    deriv (extended first) z = (1-z)/2 := by
  have A : AnalyticOnNhd ℂ Interior.parameter (ball 0 1) := by
    intro x _
    unfold Interior.parameter
    fun_prop
  have B := (Moments.dirichlet first).eqOn_of_preconnected_of_eventuallyEq
    A (convex_ball _ _).isPreconnected (mem_ball_self one_pos) main_origin
  have t : extended first =ᶠ[𝓝 z] Interior.parameter :=
    (isOpen_ball.eventually_mem l).mono fun _ m ↦ B m
  rw [t.deriv_eq]
  apply HasDerivAt.deriv
  refine (((hasDerivAt_id' z).div_const 2).fun_sub
    ((hasDerivAt_pow 2 z).div_const 4)).congr_deriv ?_
  push_cast
  ring

public lemma disk_in (l : z ∈ ball (0:ℂ) 1) :
    deriv (extended Quadratic.disk) z = 1/4 := by
  have A : AnalyticOnNhd ℂ (fun z : ℂ ↦ -1+z/4) (ball 0 1) := by
    intro x _
    fun_prop
  have B := (Moments.dirichlet _).eqOn_of_preconnected_of_eventuallyEq
    A (convex_ball _ _).isPreconnected (mem_ball_self one_pos) (Tip.two_at disk_period)
  have t : extended Quadratic.disk =ᶠ[𝓝 z] fun z ↦ -1+z/4 :=
    (isOpen_ball.eventually_mem l).mono fun _ m ↦ B m
  rw [t.deriv_eq]
  exact (((hasDerivAt_id' z).div_const 4).const_add (-1)).deriv

public lemma second_larger (a : Scale s) (z : ℂ) (l : z ∈ ball (0:ℂ) 1) :
    ‖deriv (child s halfTurn (extended first)) z‖ < ‖deriv (extended Quadratic.disk) z‖ := by
  have m := maps a halfTurn l
  have H := norm_sub_le (1:ℂ) (insert s halfTurn z)
  rw [norm_one] at H
  rw [(child_deriv a _ (Moments.dirichlet first _ m).differentiableAt).deriv,
    disk_in l, cardioid_in m,norm_mul,norm_mul,norm_neg,unit_norm,mul_one,
    Complex.norm_real,Real.norm_of_nonneg (ratio_positive _).le]
  have P : ratio halfTurn = 1/4 := by norm_num [ratio,discount,halfTurn,order_minus]
  rw [P,norm_div,norm_div,norm_one,Complex.norm_two,Complex.norm_ofNat]
  linarith only [H,mem_ball_zero_iff.mp m]

public theorem disk_positive (a : Scale s) (e : 1 < s) :
    0 < change s Quadratic.disk := by
  rw [change,Quadratic.disk,at_child,inherited,sub_pos]
  exact strict a e (good_child a halfTurn (good_chart first)) (good_chart Quadratic.disk)
    (second_larger a)

end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
