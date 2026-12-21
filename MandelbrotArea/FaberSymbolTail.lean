module

public import MandelbrotArea.FaberSymbolCut
public import MandelbrotArea.FaberSymbolBound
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

public import Ray.Multibrot.Tail
public import Ray.Koebe.Gronwall
public import Ray.Multibrot.RayBound
public import Ray.Multibrot.Rinv
public import Ray.Dynamics.Postcritical
public import Ray.Multibrot.Postcritical
public import MandelbrotArea.RayMotion

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Unconditional control of the omitted modes
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ} {A : ℂ →L[ℝ] ℂ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
open Periods (critical critical_entire)
open Finset (range)
open Block Layers
open Profile
namespace Symbol
open Dynamical Shifts
open Periods.Distortion (annulus polar_integrable)
open scoped ENNReal


variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)

variable {θ : ℝ}

open Periods.RadialSum.LogMean (Schur)

public theorem residual_cost (a : AnalyticAt ℂ f 0) (b : Summable (diskCost f))
    (F : Finset ℕ) (n : ℕ) :
    ∑ i ∈ range n, diskCost (fun z ↦ f z-cut f F z) i ≤
      (∑' i, diskCost f i) - ∑ i ∈ F, diskCost f i := by
  let I := (range n).filter fun i ↦ i ∉ F
  have d : Disjoint I F :=
    Finset.disjoint_left.mpr fun i u ↦ (Finset.mem_filter.mp u).2
  have e : ∑ i ∈ range n, diskCost (fun z ↦ f z-cut f F z) i = ∑ i ∈ I, diskCost f i := by
    unfold I
    simp only [cut_cost a,Finset.sum_filter,ite_not]
  rw [e,le_sub_iff_add_le,← Finset.sum_union d]
  exact b.sum_le_tsum _ (fun i _ ↦ cost_pos _ i)

public lemma paired_sub (a : AnalyticAt ℂ f 0) (b : AnalyticAt ℂ g 0) (i : ℕ) :
    paired (fun z ↦ f z-g z) i = paired f i - paired g i := by
  simp only [paired,mul_sub,coeff_difference (pray_at.fun_mul a) (pray_at.fun_mul b),sub_mul]

public theorem error_bound (F : Finset ℕ) (v : HasSum (paired (cut quotient F)) z) :
    ‖(dirichlet:ℂ)-z‖^2 ≤ 4*((∑' i, diskCost quotient i) -
      ∑ i ∈ F, diskCost quotient i)*dirichlet := by
  have e : HasSum (paired quotient) (dirichlet:ℂ) :=
    (Complex.ofRealCLM.hasSum derivative_sum.summable.hasSum).congr_fun fun i ↦
      paired_quotient i
  have a := quotient_analytic _ (mem_ball_self one_pos)
  exact paired_limit (a.fun_sub (cut_an _ _)) (residual_cost a quotient_sum F)
    ((e.sub v).congr_fun fun i ↦ paired_sub a (cut_an _ _) i)
end Symbol
end
end MandelbrotArea.Faber
