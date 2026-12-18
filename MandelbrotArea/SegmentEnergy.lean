module

public import MandelbrotArea.SegmentSlope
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
# The two sums controlling the slope

The first sum is a logarithmic derivative. The second one controls
the derivative of the center-crossing factor, with its sign preserved.
A square identity for the first sum separates its possible losses.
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

@[expose] public def transfer (q i : ℕ) (t : ℝ) :=
  2*rate q i t * (1-v q i t) - acc q i t

@[expose] public def slope (q i : ℕ) (t : ℝ) := D q i t^2 * (1-v q i t)

@[expose] public def energy (q j : ℕ) (t : ℝ) : ℝ :=
  (1-(v q j t)^2) / (mark q (j+1) t)^2 + 4*(v q (j+1) t)^2

@[simp] public lemma transfer_zero : transfer q 0 t = 0 := by simp [transfer]

variable (h : Shadow t q z)
include h

public lemma transfer_next (u : i < q-1) :
    transfer q (i+1) t = 2*rate q (i+1) t +
      (transfer q i t - 2*(v q (i+1) t)^2) / (2*mark q (i+1) t) := by
  have m := mark_ne h u
  rw [transfer,transfer,rate_step,v_step h u,acc_step h u]
  field_simp
  ring

public lemma analytic_slope (u : i < q) : AnalyticAt ℝ (slope q i) t :=
  ((analytic_D h u).pow 2).mul (analyticAt_const.sub (analytic_mark h u).deriv)

public lemma second (u : i < q) :
    HasDerivAt (slope q i) (D q i t^2 * transfer q i t) t := by
  unfold slope
  convert ((D_slope h u).fun_pow 2).fun_mul ((acceleration h u).const_sub 1) using 1
  unfold transfer
  ring

public lemma energy_eq (u : i < q-1) :
    energy q i t = -4*(v q (i+1) t/mark q (i+1) t) := by
  have m := mark_ne h u
  rw [energy,v_step h u]
  field_simp
  ring

public theorem square_identity (u : i < q) :
    ∑ j ∈ Finset.range i, energy q j t = -4*rate q i t := by
  rw [rate,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj ↦ energy_eq h (by have := Finset.mem_range.mp hj; omega)

omit h in
private lemma at_mark (a : Hit t q) (l : i < q) : mark q i t = Q t (q-i) := by
  rw [identify (at_center a) l,realMark,← critical_eq,crit_Q,
    Nat.sub_add_cancel (by omega),Complex.ofReal_re]

omit h in
public lemma center_gain (a : Hit t q) (l : i < q) : D q i t * d t (q-i) = d t q := by
  induction i with
  | zero => simp [D]
  | succ i ih =>
    have e := ih (by omega)
    rw [show q-i=q-(i+1)+1 by omega,d_next t (by omega)] at e
    simp only [D,at_mark a l]
    rw [← e]
    ring

omit h in
public lemma center_force (a : Hit t q) (l : i < q) :
    D q i t * (u t (q-i) - v q i t) = u t q := by
  induction i with
  | zero => simp [D]
  | succ i ih =>
    have e := ih (by omega)
    rw [show q-i=q-(i+1)+1 by omega,u_next,v_step (at_center a) (by omega),at_mark a l] at e
    simp only [D,at_mark a l]
    rw [← e]
    ring

omit h in
public theorem endpoint (a : Hit t q) :
    slope q (q-1) t = deriv (height q) t := by
  have p := a.pos
  have s := center_gain a (i:=q-1) (by omega)
  have y := center_force a (i:=q-1) (by omega)
  rw [show q-(q-1)=1 by omega,d_one,mul_one] at s
  rw [show q-(q-1)=1 by omega,show u t 1=1 by simp [u_next,u_zero]] at y
  rw [slope,a.slope.deriv,← s,← y]
  ring



end Segment

end
end MandelbrotArea.Rigidity
