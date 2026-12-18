module

public import MandelbrotArea.RealSegment
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Derivatives of the backward orbit

The logarithmic derivative of the signed dynamical derivative is a
sum of first velocities divided by the corresponding marks. The
acceleration recurrence retains the signs of all contributions.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

namespace Segment

open Renorm Renorm.RealBounds

variable {a c : ℝ} {r : ℝ} {n i j q : ℕ} {g : ℂ → ℂ}
variable {z : ℂ} {K η : ℝ}

variable {t : ℝ}

@[expose] public def v (q i : ℕ) := deriv (mark q i)
@[expose] public def acc (q i : ℕ) := deriv (v q i)

@[expose] public def D (q : ℕ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 1
  | i+1 => fun t ↦ 2 * mark q (i+1) t * D q i t

@[expose] public def rate (q i : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.range i, v q (j+1) t / mark q (j+1) t

@[simp] public lemma v_zero (q : ℕ) : v q 0 t = 0 := by simp [v,mark]
@[simp] public lemma acc_zero (q : ℕ) : acc q 0 t = 0 := by simp [acc,v,mark]
@[simp] public lemma rate_zero (q : ℕ) : rate q 0 t = 0 := by simp [rate]

public lemma rate_step (q i : ℕ) (t : ℝ) :
    rate q (i+1) t = rate q i t + v q (i+1) t / mark q (i+1) t :=
  Finset.sum_range_succ _ _

variable (h : Shadow t q z)
include h

public lemma velocity (u : i < q) : HasDerivAt (mark q i) (v q i t) t :=
  (analytic_mark h u).differentiableAt.hasDerivAt

public lemma acceleration (u : i < q) : HasDerivAt (v q i) (acc q i t) t :=
  (analytic_mark h u).deriv.differentiableAt.hasDerivAt

public lemma near_velocity (u : i < q-1) : v q i =ᶠ[𝓝 t] fun x ↦
    2 * mark q (i+1) x * v q (i+1) x + 1 := by
  have f := (near_step h u).eventuallyEq_nhds
  filter_upwards [f,(analytic_mark h (i:=i+1) (by omega)).eventually_analyticAt] with a e l
  rw [v,e.deriv_eq]
  simpa [v] using ((l.differentiableAt.hasDerivAt.fun_pow 2).fun_add (hasDerivAt_id' a)).deriv

public lemma v_step (u : i < q-1) :
    v q i t = 2 * mark q (i+1) t * v q (i+1) t + 1 := (near_velocity h u).eq_of_nhds

public lemma acc_step (u : i < q-1) :
    acc q i t = 2 * mark q (i+1) t * acc q (i+1) t + 2*(v q (i+1) t)^2 := by
  have l := velocity h (i := i+1) (by omega)
  have d := acceleration h (i := i+1) (by omega)
  have j := ((l.const_mul 2).fun_mul d).add_const 1
  rw [acc,(near_velocity h u).deriv_eq,j.deriv]
  ring

public lemma D_ne (u : i < q) : D q i t ≠ 0 := by
  induction i with
  | zero => exact one_ne_zero
  | succ i ih =>
    exact mul_ne_zero (mul_ne_zero two_ne_zero (mark_ne h (by omega))) (ih (by omega))

public lemma analytic_D (u : i < q) : AnalyticAt ℝ (D q i) t := by
  induction i with
  | zero => rw [D]; exact analyticAt_const
  | succ i ih =>
    rw [D]
    exact (analyticAt_const.mul (analytic_mark h u)).mul (ih (by omega))

public lemma D_slope (u : i < q) :
    HasDerivAt (D q i) (rate q i t * D q i t) t := by
  induction i with
  | zero => simpa [D] using hasDerivAt_const t (1:ℝ)
  | succ i ih =>
    have e := mark_ne h (i := i) (by omega)
    rw [D,rate_step]
    convert ((velocity h u).const_mul 2).mul (ih (by omega)) using 1
    dsimp
    field_simp
    ring

public lemma D_scale (u : i < q) :
    |D q i t| * realWeight t z (q-i) = realWeight t z q := by
  induction i with
  | zero => simp [D]
  | succ i ih =>
    have b := ih (by omega)
    rw [show q-i = q-(i+1)+1 by omega,h.weight (by omega) (by omega)] at b
    simpa only [D,identify h u,abs_mul,mul_left_comm,mul_comm,mul_assoc] using b

public lemma D_abs (p : 0 < q) : |D q (q-1) t| = realWeight t z q := by
  have l := D_scale h (i := q-1) (by omega)
  rwa [show q-(q-1)=1 by omega,show realWeight t z 1=1 by simp [realWeight,orbit],
    mul_one] at l

end Segment

end
end MandelbrotArea.Rigidity
