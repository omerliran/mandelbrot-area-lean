module

public import MandelbrotArea.FaberTail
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
# All dyadic Faber polynomials are critical iterates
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
@[expose] public def rest (n : ℕ) := tail (cascade 2 n) (2^n)

public lemma cascade_chart (h : z ∈ punctured) (n : ℕ) :
    cascade 2 n z = z^(2^n)*critical n (param z) := by
  have p : z ≠ 0 := h.2
  induction n with
  | zero =>
    rw [cascade_zero h.1,critical,id_eq,param,pow_zero,pow_one]
    field_simp
  | succ n ih =>
    rw [cascade_succ h.1,critical,ih,mul_pow,mul_add,← pow_mul,← pow_succ]
    congr 1
    rw [pow_sub₀ _ p (show 1 ≤ 2^(n+1) from Nat.one_le_two_pow),pow_one,param]
    ring

public lemma rest_coeff (n j : ℕ) : coeff (rest n) j = a n (2^n+j) :=
  tail_coeff (cascade_analytic (mem_ball_self one_pos)).analyticAt _ _

public lemma rest_expand (n : ℕ) (z : ℂ) :
    z^(2^n) * rest n z = cascade 2 n z - 1 := by
  have t : ∀ j, 0 < j → j < 2^n → coeff (cascade 2 n) j = 0 := by
    rintro (_ | j) p h
    · omega
    exact a_vanish h
  simpa only [cascade_z0,rest] using tail_recover
    (cascade_analytic (mem_ball_self one_pos)).analyticAt t (by positivity) z

/-- The monic polynomial of degree 2^n selected by the exterior chart
is exactly the nth iterate of the critical value. -/
public theorem dyadic (n : ℕ) : Row (critical n) (2^n) (rest n) := by
  refine ⟨by positivity,(critical_entire n).analyticAt,
    fun _ e ↦ tail_analytic (cascade_analytic e).analyticAt _,?_⟩
  intro z e
  have A := rest_expand n z
  rw [cascade_chart e] at A
  have p := pow_ne_zero (2^n) (show z ≠ 0 from e.2)
  apply mul_left_cancel₀ p
  rw [Function.comp_apply,singular,mul_add,mul_inv_cancel₀ p,A,add_sub_cancel]
end
end MandelbrotArea.Faber
