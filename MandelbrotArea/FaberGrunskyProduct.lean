module

public import MandelbrotArea.FaberGrunskyCompare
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
# An unweighted inverse formula on the null fibers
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

public lemma zero_row (f : ℂ → ℂ) (m : ℕ) : matrix f 0 m = 0 := by
  rw [matrix,front]
  cases m with
  | zero => exact Reversion.zero _
  | succ m => simp [MandelbrotArea.coeff]

public lemma transpose (a : AnalyticAt ℂ f 0) (v : f 0 = 1) (q : 0 < m) (j : ℕ) :
    (j:ℂ)*matrix f m j = (m:ℂ)*matrix f j m := by
  cases j with
  | zero => rw [zero_row,Nat.cast_zero,mul_zero,zero_mul]
  | succ j => exact analytic_symmetry a v q (Nat.succ_pos j)

public lemma product (a : AnalyticAt ℂ f 0) (v : f 0 = 1) (q : 0 < m) (j d : ℕ) :
    (j:ℂ) * (conj (matrix f d j)*matrix f m j) / (m:ℂ) =
      conj (matrix f d j)*matrix f j m := by
  rw [mul_left_comm,transpose a v q j,mul_left_comm,mul_div_cancel_left₀ _
    (Nat.cast_ne_zero.mpr q.ne')]

public theorem inverse (a : AnalyticOnNhd ℂ f (ball 0 1)) (v : f 0 = 1)
    (e : ∀ z ∈ punctured, f z = z*g z) (h : Frame g) (b : volume (Mirror.region g) = 0)
    (p : 0 < d) (q : 0 < m) :
    HasSum (fun j : ℕ ↦ conj (matrix f d j)*matrix f j m)
      (if m=d then (1:ℂ) else 0) := by
  have t := (unit a v e h b p q).div_const (m:ℂ)
  rw [ite_div,zero_div,div_self (Nat.cast_ne_zero.mpr q.ne')] at t
  exact t.congr_fun fun j ↦ (product (a _ (mem_ball_self one_pos)) v q j d).symm

public theorem typical_inverse : ∀ᵐ θ ∂volume.restrict Harmonic.angles,
    ∀ d m : ℕ, 0 < d → 0 < m →
    HasSum (fun j : ℕ ↦ conj (matrix (numerator (Harmonic.land θ)) d j)*
      matrix (numerator (Harmonic.land θ)) j m) (if m=d then (1:ℂ) else 0) := by
  filter_upwards [Harmonic.membership,Pull.typical_null] with θ h t
  obtain ⟨b,e⟩ := fiber h
  rw [← e] at t
  exact fun d m ↦ inverse (julia_analytic h) (Dynamical.zero _) (fun _ w ↦ Dynamical.off w.2 _) b t
end Grunsky
end
end MandelbrotArea.Faber
