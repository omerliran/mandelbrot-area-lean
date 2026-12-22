module

public import MandelbrotArea.FaberMirrorTransport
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
# Pairing of polynomial rows at a common interior radius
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
namespace Mirror
open Periods.Parapuzzle Periods.Renorm Periods.Renorm.Julia Periods.Renorm.Access
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff
open Dynamical
variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

/-- A Faber polynomial for an exterior chart with pole order d and analytic remainder u. -/
public structure Row (g : ℂ → ℂ) (P : ℂ → ℂ) (d : ℕ) (u : ℂ → ℂ) : Prop where
  pos : 0 < d
  entire : ∀ z, AnalyticAt ℂ P z
  analytic : AnalyticOnNhd ℂ u (ball 0 1)
  expand : EqOn (P ∘ g) (singular d u) punctured

public lemma Row.local_eq (H : Row g P d u) (h : z ∈ punctured) :
    P ∘ g =ᶠ[𝓝 z] singular d u :=
  H.expand.eventuallyEq_of_mem ((isOpen_ball.sdiff isClosed_singleton).mem_nhds h)

public lemma Row.boundary (hG : Frame g) (H : Row g P d u) (K : Row g Q m v)
    (p : 1/2 ≤ R) (q : R < 1) (h : z ∈ sphere (0:ℂ) R) :
    chart g P Q z = form (singular d u) (singular m v) z := by
  have t := mem_sphere_zero_iff_norm.mp h
  have A : z ∈ punctured :=
    ⟨mem_ball_zero_iff.mpr (t.trans_lt q),norm_pos_iff.mp (by linarith only [t,p])⟩
  have L := hG.bound A (t.symm ▸ p)
  rw [(chart_off A.2).eq_of_nhds,Faber.pull,
    (cut_local (show ‖g z‖ < 9 by linarith only [L])).eq_of_nhds,
    ← Faber.pull,pull_form (K.entire _) (hG.analytic _ A)]
  rw [form,form,(H.local_eq A).eq_of_nhds,(K.local_eq A).deriv_eq]

public lemma Row.balance (hG : Frame g) (H : Row g P d u) (K : Row g Q m v) (l : m ≤ d)
    (p : 1/2 ≤ R) (q : R < 1) :
    2 * pairing (ball (0:ℂ) R) u v =
      (∫ z in ball (0:ℂ) R, bar (chart g P Q) z) + (2*π) • mainTerm d m R := by
  have y := closedBall_subset_ball (x:=(0:ℂ)) q
  have C := transfer (by linarith only [p] : 0 < R) l K.pos
    (H.analytic.mono y) (K.analytic.mono y)
    (fun _ w ↦ hG.chart_cont H.entire K.entire (y w)) (fun _ w ↦ H.boundary hG K p q w)
  have E (z) (a : z ∈ ball (0:ℂ) R) :
      bar (form u v) z = 2 * (conj (deriv u z)*deriv v z) :=
    form_bar (H.analytic z (ball_subset_ball q.le a)) (K.analytic z (ball_subset_ball q.le a))
  rw [setIntegral_congr_fun measurableSet_ball E,integral_const_mul,smul_neg] at C
  unfold pairing
  exact eq_add_of_sub_eq (by linear_combination -C)
end Mirror
end
end MandelbrotArea.Faber
