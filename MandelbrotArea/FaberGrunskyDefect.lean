module

public import MandelbrotArea.FaberGrunskyProduct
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

public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# The omitted-region pairing is the defect of the matrix product
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
open Periods (critical critical_entire)
open Finset (range)
open Block Layers
open Profile
namespace Grunsky
open Periods.Parapuzzle Periods.Renorm Periods.Renorm.Julia Periods.Renorm.Access
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff
open Dynamical
variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}
open Mirror
variable {s₀ t₀ : ℕ → ℂ}

public theorem defect (a : AnalyticOnNhd ℂ f (ball 0 1)) (v : f 0 = 1)
    (e : ∀ z ∈ punctured, f z = z*g z) (h : Frame g) (q : 0 < m) (l : m ≤ d) :
    HasSum (fun j : ℕ ↦ conj (matrix f d j)*matrix f j m)
      ((0:ℂ)^(d-m) - pairing (Mirror.region g) (poly f d principal) (poly f m principal)
        / ((π:ℂ)*m)) := by
  have t := (((row a v e (q.trans_le l)).series h (row a v e q) l).div_const (π:ℂ)).div_const
    (m:ℂ)
  have k := a _ (mem_ball_self one_pos)
  have z : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [sub_div,mul_div_cancel_left₀ _ z,sub_div,mul_div_cancel_left₀ _
    (Nat.cast_ne_zero.mpr q.ne'),div_div] at t
  refine t.congr_fun fun j ↦ ?_
  rw [entry,residual_coeff k,residual_coeff k,mul_assoc (π:ℂ),mul_div_cancel_left₀ _ z,
    product k v q]

public lemma parameter : Frame param ∧ Mirror.region param = M := by
  refine ⟨⟨param_inj,pray 2,pray_analyticOnNhd,pray_zero,fun _ h ↦ pray_ne_zero h,?_⟩,?_⟩
  · intro z u
    have r : z ≠ 0 := u.2
    unfold param
    field_simp
  · rw [Mirror.region,param_image,compl_compl]
end Grunsky
end
end MandelbrotArea.Faber
