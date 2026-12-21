module

public import MandelbrotArea.FaberFinite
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
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Exact mixed Faber identity with a full disk integral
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

variable {ρ : ℕ → ℝ}
public lemma product_finite (h : AnalyticOnNhd ℂ u S) (k : AnalyticOnNhd ℂ v S)
    (s : MeasurableSet S) (p : IntegrableOn (density u) S) (q : IntegrableOn (density v) S) :
    IntegrableOn (fun z ↦ conj (deriv u z)*deriv v z) S := by
  have H : ContinuousOn (fun z ↦ conj (deriv u z)*deriv v z) S :=
    fun _ e ↦ (((Complex.conjCLE.continuousAt.comp
      (h _ e).deriv.continuousAt).mul (k _ e).deriv.continuousAt)).continuousWithinAt
  apply (p.add q).mono' (H.aestronglyMeasurable s)
  filter_upwards with z
  rw [norm_mul,RCLike.norm_conj]
  change ‖deriv u z‖ * ‖deriv v z‖ ≤ ‖deriv u z‖^2 + ‖deriv v z‖^2
  nlinarith only [sq_nonneg (‖deriv u z‖-‖deriv v z‖),
    sq_nonneg ‖deriv u z‖,sq_nonneg ‖deriv v z‖]

public theorem Row.identity (H : Row P d u) (K : Row Q m v) (l : m ≤ d) :
    pairing MandelbrotArea.M P Q + pairing (ball (0:ℂ) 1) u v = (π:ℂ)*((m:ℂ)*0^(d-m)) := by
  obtain ⟨ρ,p,q,b⟩ := exists_seq_strictMono_tendsto' (show (1:ℝ)/2 < 1 by norm_num)
  have F := product_finite H.analytic K.analytic measurableSet_ball H.finite K.finite
  have T := disk_integral p.monotone (fun n ↦ (q n).2) b F
  have E : pairing (ball (0:ℂ) 1) u v = _ :=
    tendsto_nhds_unique T (H.pair_limit K l p.monotone q b)
  rw [E,add_sub_cancel]
end
end MandelbrotArea.Faber
