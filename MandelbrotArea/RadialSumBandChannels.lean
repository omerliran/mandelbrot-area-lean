module

public import MandelbrotArea.RadialSumBandResidual
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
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
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Prime channel subtraction with all residual terms controlled
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Band

open Susceptibility Rotation Forward Transfer Deform
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s : ℕ}

@[expose] public def center (q r : ℕ) :=
  -(multiplier q r 1 * (scaleAt q ^ q * extraction q r))

public lemma residue_source (q r : ℕ) (e : 0 < d) (k : ℕ) :
    error q r d k = multiplier q r d *
      (scaleAt q ^ (q*d*k) * k * Rotation.combined (q+r-1) (q*d) k)
        + if k=1 then -(if d=1 then center q r else 0) else 0 := by
  rw [error,residue,mul_add,mul_add]
  by_cases h : d=1
  · subst d
    by_cases y : k=1
    · subst k
      simp [center]
    simp [y]
  have a : d*k ≠ 1 := by
    intro b
    have u : 0 < k := by by_contra! w;rw [show k=0 by omega,mul_zero] at b;omega
    have := Nat.le_mul_of_pos_right d u
    omega
  simp [h,a]

public theorem residual_eq (t : Window q r) (e : 0 < d) :
    Deform.moment (q*d) (inverseMoment (q+r-1)) (Deform.radius q) 1 -
      (if d=1 then center q r else 0) =
      (∑' k, error q r d k) + Deform.boundary (q+r-1) (q*d) (scaleAt q) := by
  have y := (Deform.group_sum (q+r-1) (q*d) (radius_inside t.pos) (norm_one (α:=ℂ))).add
    (hasSum_ite_eq 1 (-(if d=1 then center q r else 0)))
  have b := (y.congr_fun (g:=error q r d) (residue_source q r e)).tsum_eq
  rw [b,scaleAt]
  ring

public lemma polar_bound (t : Window q r) (e : 0 < d) :
    ‖Deform.boundary (q+r-1) (q*d) (scaleAt q)‖ ≤ π * (expense q r * (q:ℝ)^4) := by
  have := expense_pos q r
  rw [polar_eq t e,norm_mul]
  refine mul_le_mul (multiplier_bound _ _ _) ?_ (norm_nonneg _) Real.pi_pos.le
  split
  · rw [norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_of_nonneg (main_pos _ _).le,
      Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (main_square _ _) (by positivity)
  rw [norm_zero]
  positivity

@[expose] public def budget (q r : ℕ) := 81*π*(q:ℝ)^4 * expense q r

public lemma budget_pos (t : Window q r) : 0 < budget q r := by
  have := t.pos
  have := expense_pos q r
  unfold budget
  positivity

public lemma coarse (t : Window q r) :
    2*(π * price q r) + π * (expense q r * (q:ℝ)^4) ≤ budget q r := by
  have h : (↑(q+r):ℝ) ≤ 2*q := by exact_mod_cast t.less.le
  have y : (q:ℝ) ≤ (q:ℝ)^4 := le_self_pow₀ (by exact_mod_cast t.pos) (by decide)
  have u : 40*(↑(q+r):ℝ) ≤ 80*(q:ℝ)^4 := by linarith
  have w := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u Real.pi_pos.le)
    (expense_pos q r).le
  rw [price,budget]
  linarith only [w]

public theorem channel_bound (t : Window q r) (n : ℕ) :
    ‖channelAt q n (Inner.power (q+r)) - (if n=q then center q r else 0)‖ ≤ budget q r := by
  have g := budget_pos t
  rw [channelAt]
  split
  next h =>
    obtain ⟨d,rfl⟩ := h
    rcases Nat.eq_zero_or_pos d with a|e
    · simp [a,Deform.moment,t.prime.ne_zero.symm,g.le]
    have y : q*d=q ↔ d=1 := by
      conv_lhs => rhs;rw [←mul_one q]
      exact Nat.mul_left_cancel_iff t.pos
    have i : Inner.power (q+r) = inverseMoment (q+r-1) := by
      funext c
      rw [Inner.power,inverseMoment,show q+r-1+2=q+r+1 by have := t.pos;omega]
    simp only [i,y,residual_eq t e]
    exact ((norm_add_le _ _).trans (add_le_add (total_bound t e) (polar_bound t e))).trans
      (coarse t)
  next h =>
    have u : n ≠ q := fun a ↦ h (a ▸ dvd_refl q)
    rw [ite_eq_right u,sub_zero,norm_zero]
    exact g.le

end TracePair.Band

end
end MandelbrotArea.Periods.RadialSum
