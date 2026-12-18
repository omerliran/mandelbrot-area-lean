module

public import MandelbrotArea.CubicLocation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Logarithmic control on a small fraction of a disk

A lower modulus bound and a value at one point control the modulus
on the scale of the radius divided by a logarithm.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {p q' j' k' N M₀ : ℕ} {L C A : ℝ}
open Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

public lemma from_real (p : 0 < R) (q : 0 < B) (u : AnalyticOnNhd ℂ f (ball c R))
    (e : f c = 0) (h : ∀ x ∈ ball c R, (f x).re ≤ B) (a : z ∈ ball c R) :
    ‖f z‖ ≤ 2*B*dist c z / (R-dist c z) := by
  let g := fun x ↦ f (x+c)
  have l (x) (hx : x ∈ ball (0:ℂ) R) : x+c ∈ ball c R := by
    simpa [mem_ball,dist_eq_norm] using hx
  have d : DifferentiableOn ℂ g (ball 0 R) := fun x hx ↦
    ((u _ (l x hx)).differentiableAt.comp x (differentiableAt_id.add_const c)).differentiableWithinAt
  have t : ‖z-c‖ < R := by rwa [mem_ball,dist_eq_norm] at a
  have s := Complex.borelCaratheodory_zero q d (fun x hx ↦ h _ (l x hx)) p
    (mem_ball_zero_iff.mpr t) (by simpa [g] using e)
  rw [dist_comm,dist_eq_norm]
  simpa only [g,sub_add_cancel,mul_assoc] using s

public theorem compare_modulus (p : 0 < R) (b : 0 < B) (a : 1 < A)
    (u : AnalyticOnNhd ℂ f (ball c R)) (h : ∀ x ∈ ball c R, 1 ≤ B * ‖f x‖)
    (v : B * ‖f c‖ ≤ A) (m : z ∈ ball c R)
    (t : 2 * Real.log A * dist c z ≤ R-dist c z) :
    ‖f z‖ ≤ Real.exp 1 * ‖f c‖ := by
  have l (x) (d : x ∈ ball c R) : 0 < ‖f x‖ :=
    pos_of_mul_pos_right (one_pos.trans_le (h x d)) b.le
  obtain ⟨g,j,_,e⟩ := u.exists_log fun x d ↦ norm_pos_iff.mp (l x d)
  have w : c ∈ ball c R := mem_ball_self p
  have d (x) (y : x ∈ ball c R) : Real.log ‖f x‖ = (g x).re := by
    rw [e _ y,Complex.norm_exp,Real.log_exp]
  have r : AnalyticOnNhd ℂ (fun x ↦ g c - g x) (ball c R) :=
    fun x y ↦ analyticAt_const.sub (j x y)
  have k := from_real p (Real.log_pos a) r (sub_self _) (by
    intro x y
    have h₀ := Real.log_nonneg (h x y)
    have h₁ := Real.log_le_log (mul_pos b (l c w)) v
    rw [Real.log_mul b.ne' (l _ y).ne',d _ y] at h₀
    rw [Real.log_mul b.ne' (l _ w).ne',d _ w] at h₁
    rw [Complex.sub_re]
    linarith) m
  have q : dist c z < R := by rwa [dist_comm,← mem_ball]
  have i := k.trans (div_le_one_of_le₀ t (sub_nonneg.mpr q.le))
  have y := (Complex.abs_re_le_norm (g c - g z)).trans i
  rw [Complex.sub_re,abs_le] at y
  rw [e _ w,e _ m,Complex.norm_exp,Complex.norm_exp,← Real.exp_add,Real.exp_le_exp]
  linarith

end
end MandelbrotArea.Periods.Renorm.Visits
