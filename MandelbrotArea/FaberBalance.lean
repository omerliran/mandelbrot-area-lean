module

public import MandelbrotArea.FaberTransport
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
# Finite-radius identity for unequal or equal orders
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

public lemma Row.boundary (H : Row P d u) (K : Row Q m v)
    (p : 1/2 ≤ R) (q : R < 1) (h : z ∈ sphere (0:ℂ) R) :
    chart P Q z = form (singular d u) (singular m v) z := by
  have t := mem_sphere_zero_iff_norm.mp h
  have A : z ∈ punctured :=
    ⟨mem_ball_zero_iff.mpr (t.trans_lt q),norm_pos_iff.mp (by linarith only [t,p])⟩
  have L := exterior_bound A (t.symm ▸ p)
  rw [(chart_off A.2).eq_of_nhds,Faber.pull,
    (cut_local (show ‖param z‖ < 9 by linarith only [L])).eq_of_nhds,
    ← Faber.pull,pull_form (K.entire _) (param_analytic _ A)]
  rw [form,form,(H.local_eq A).eq_of_nhds,(K.local_eq A).deriv_eq]

public lemma Row.balance (H : Row P d u) (K : Row Q m v) (l : m ≤ d)
    (p : 1/2 ≤ R) (q : R < 1) :
    2 * pairing (ball (0:ℂ) R) u v =
      (∫ z in ball (0:ℂ) R, bar (chart P Q) z) + (2*π) • mainTerm d m R := by
  have y := closedBall_subset_ball (x:=(0:ℂ)) q
  have C := transfer (by linarith only [p] : 0 < R) l K.pos
    (H.analytic.mono y) (K.analytic.mono y)
    (fun _ w ↦ chart_cont H.entire K.entire (y w)) (fun _ w ↦ H.boundary K p q w)
  have E (z) (a : z ∈ ball (0:ℂ) R) :
      bar (form u v) z = 2 * (conj (deriv u z)*deriv v z) :=
    form_bar (H.analytic z (ball_subset_ball q.le a)) (K.analytic z (ball_subset_ball q.le a))
  rw [setIntegral_congr_fun measurableSet_ball E,integral_const_mul,smul_neg] at C
  unfold pairing
  exact eq_add_of_sub_eq (by linear_combination -C)
end
end MandelbrotArea.Faber
