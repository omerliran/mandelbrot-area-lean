module

public import MandelbrotArea.FaberCompare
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
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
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
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Control at both ends of the exterior chart
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w a b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ} {A : ℂ →L[ℝ] ℂ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

public lemma reciprocal (z : ℂ) : (param z)⁻¹ = z / pray 2 z := by
  rw [param,mul_inv,inv_inv,div_eq_mul_inv]

public lemma exterior_bound (a : z ∈ punctured) (q : 1/2 ≤ ‖z‖) : ‖param z‖ ≤ 8 := by
  let F := fun w : ℂ ↦ w / pray 2 w
  have A : AnalyticOnNhd ℂ F (ball 0 1) :=
    fun w h ↦ analyticAt_id.div (pray_analyticOnNhd w h) (pray_ne_zero h)
  have E : InjOn F (ball 0 1) := by
    have Z (w) (h : w ∈ ball (0:ℂ) 1) : F w = 0 ↔ w = 0 := by
      simp [F,div_eq_zero_iff,pray_ne_zero (d:=2) h]
    intro x u y v e
    by_cases l : x = 0
    · exact l.trans ((Z _ v).mp (e.symm.trans ((Z _ u).mpr l))).symm
    have t : y ≠ 0 := mt (fun p ↦ (Z _ u).mp (e.trans ((Z _ v).mpr p))) l
    apply param_inj ⟨u,l⟩ ⟨v,t⟩
    apply inv_injective
    rwa [reciprocal,reciprocal]
  have d : deriv F 0 = 1 := by
    have g := (hasDerivAt_id' (0:ℂ)).div
      ((pray_analyticOnNhd (d:=2) 0 (mem_ball_self one_pos)).differentiableAt.hasDerivAt)
      (by simp)
    change deriv ((fun x : ℂ ↦ x) / pray 2) 0 = 1
    simpa using g.deriv
  have H := koebe_quarter' (A.mono (ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1)))
    (E.mono (ball_subset_ball (by norm_num)))
  rw [d,norm_one,show F 0=0 by simp [F]] at H
  by_contra! W
  have B : F z ∈ ball 0 (1/2*1/4) := by
    rw [mem_ball_zero_iff,show F z = (param z)⁻¹ from (reciprocal z).symm,norm_inv]
    rw [← one_div,div_lt_iff₀ (by linarith only [W])]
    linarith only [W]
  obtain ⟨y,Y,Z⟩ := H B
  have J := E (ball_subset_ball (by norm_num) Y) a.1 Z
  exact q.not_gt (J ▸ mem_ball_zero_iff.mp Y)

public lemma exterior_large : ∀ᶠ z in 𝓝[≠] (0:ℂ), 10 ≤ ‖param z‖ := by
  have H := (pray_analyticOnNhd (d:=2) 0 (mem_ball_self one_pos)).continuousAt.norm
  have D := H.eventually (lt_mem_nhds (show 1/2 < ‖pray 2 0‖ by simp;norm_num))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds D,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1/20)),
    self_mem_nhdsWithin] with z e t w
  have p := norm_pos_iff.mpr (show z ≠ 0 from w)
  rw [param,norm_mul,norm_inv,← div_eq_inv_mul,le_div_iff₀ p]
  linarith only [show 1/2 < ‖pray 2 z‖ from e,mem_ball_zero_iff.mp t]
end
end MandelbrotArea.Faber
