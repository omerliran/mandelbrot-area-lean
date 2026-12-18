module

public import MandelbrotArea.RadialSumEndLaurent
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
public import Mathlib.Analysis.Complex.SqrtDeriv

/-!
# Rationalization of both boundary branches on a single arc
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Endpoint

open Susceptibility Rotation
open Real (circleAverage)
open Complex (I)
variable {u v : ℂ} {r s : ℕ}

variable {θ : ℝ}

@[expose] public def half (θ : ℝ) := unit (θ/2)
@[expose] public def path (θ : ℝ) := -root (unit θ) + I*half θ

public lemma half_sq (θ : ℝ) : half θ ^ 2 = unit θ := by
  rw [half,unit_formula,unit_formula,sq,←Complex.exp_add,Complex.ofReal_div,
    Complex.ofReal_ofNat]
  congr 1
  ring

public lemma half_pos (e : θ ∈ Ioo 0 (2*π)) : 0 < (half θ).im := by
  rw [half,unit_formula,Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [e.1]) (by linarith [e.2])

public lemma path_zero : path 0 = I := by
  simp [path,half,unit_zero,root]

public lemma path_one : path (2*π) = -I := by
  rw [path,half,unit_one,show 2*π/2=π by ring,unit_formula,Complex.exp_pi_mul_I]
  simp [root]

public lemma regular_path (e : θ ∈ Icc 0 (2*π)) : -path θ ∈ Complex.slitPlane := by
  rcases e.1.eq_or_lt with h|h
  · rw [← h,path_zero]
    exact Or.inr (by simp)
  rcases e.2.eq_or_lt with b|b
  · rw [b,path_one]
    exact Or.inr (by simp)
  left
  rw [path,Complex.neg_re,Complex.add_re,Complex.neg_re,Complex.I_mul_re]
  linarith [root_re (unit θ),half_pos ⟨h,b⟩]

public lemma path_ne (e : θ ∈ Icc 0 (2*π)) : path θ ≠ 0 :=
  neg_ne_zero.mp (Complex.slitPlane_ne_zero (regular_path e))

public lemma quadratic (θ : ℝ) : path θ ^ 2 - 1 = 2 * I * half θ * path θ := by
  rw [path]
  linear_combination square (unit θ) + half_sq θ - (half θ)^2 * Complex.I_sq

public lemma W_path (e : θ ∈ Icc 0 (2*π)) :
    W (unit θ) = (1+path θ)^2/(2*path θ) := by
  rw [eq_div_iff (mul_ne_zero two_ne_zero (path_ne e)),W]
  have y : root (unit θ) = I*half θ - path θ := by rw [path];ring
  rw [y]
  linear_combination quadratic θ

public lemma half_phase (θ : ℝ) :
    half θ * (↑(2*(half θ).im):ℂ) = I*(1-unit θ) := by
  have h := phase (unit_norm (θ/2))
  change half θ * conj (half θ) = 1 at h
  have b := Complex.sub_conj (half θ)
  have a : (↑(2*(half θ).im):ℂ) = -I * (half θ - conj (half θ)) := by
    rw [b]
    linear_combination ↑(2*(half θ).im) * Complex.I_sq
  rw [a]
  linear_combination I * h - I * half_sq θ

public lemma conjugate_root (e : θ ∈ Ioo 0 (2*π)) :
    half θ * conj (root (unit θ)) = I*root (unit θ) := by
  have a := half_phase θ
  have b := congrArg norm a
  rw [norm_mul,show ‖half θ‖=1 from unit_norm _,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (mul_pos two_pos (half_pos e)),norm_mul,Complex.norm_I,one_mul] at b
  apply mul_right_cancel₀ (root_ne (unit_regular e))
  rw [mul_assoc, mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq,←norm_pow,square,
    ←b,a,mul_assoc,←sq,square]

public lemma W_conj (e : θ ∈ Ioo 0 (2*π)) :
    conj ((W (unit θ))⁻¹) = (1-path θ^2)/2 := by
  have h : (1-path θ^2)/2 = half θ * (half θ + I*root (unit θ)) := by
    rw [path]
    linear_combination -square (unit θ)/2 - half_sq θ/2 - (half θ)^2 * Complex.I_sq/2
  have b := W_ne (unit_ne θ)
  rw [map_inv₀,h,inv_eq_of_mul_eq_one_left]
  rw [W,map_sub,map_one,mul_right_comm, mul_sub, mul_one,conjugate_root e]
  linear_combination half_sq θ + square (unit θ) - root (unit θ)^2 * Complex.I_sq

end TracePair.Endpoint

end
end MandelbrotArea.Periods.RadialSum
