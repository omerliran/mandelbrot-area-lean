module

public import MandelbrotArea.SingleEstimate
public import MandelbrotArea.CubicHarnack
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
Comparison of the divided difference on a fixed fraction of the disk
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

public theorem compare_at_scale (p : 0 < R) (b : 0 < B) (a : 1 < A)
    (u : AnalyticOnNhd ℂ f (ball c R)) (h : ∀ x ∈ ball c R, 1 ≤ B * ‖f x‖)
    (v : B * ‖f c‖ ≤ A) (m : z ∈ ball c R)
    (t : dist c z ≤ L*(R-dist c z)) :
    ‖f z‖ ≤ Real.exp (2*Real.log A*L) * ‖f c‖ := by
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
  have i : ‖g c - g z‖ ≤ 2*Real.log A*L := by
    apply k.trans
    rw [div_le_iff₀ (sub_pos.mpr q),mul_assoc (2*Real.log A)]
    exact mul_le_mul_of_nonneg_left t (mul_nonneg (by norm_num) (Real.log_pos a).le)
  have y := (Complex.abs_re_le_norm (g c - g z)).trans i
  rw [Complex.sub_re,abs_le] at y
  rw [e _ w,e _ m,Complex.norm_exp,Complex.norm_exp,← Real.exp_add,Real.exp_le_exp]
  linarith

public theorem core_quotient (l : 0 ≤ L) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c : ℂ} {H : ↑components} {R r D : ℝ},
      Core c R r D L → c ∉ attracting → Single c (central H).val R (period H-1) →
      (central H).val ∈ closedBall c r → ∀ x ∈ ball c r, 1 ≤ K*r*‖quotient H x‖ := by
  obtain ⟨C,k,y⟩ := single_floor L
  have j := allowance_large k l
  refine ⟨2*allowance C L,by linarith only [j],?_⟩
  intro c H R r D d s u b x e
  by_cases v : x = (central H).val
  · subst x
    rw [quotient_center]
    have p := jac_pos H
    have q : c ∉ ball (central H).val (1/(4*jac H)) :=
      fun m ↦ outside_component s H ((center_estimate H).1 m)
    rw [mem_ball,not_lt,div_le_iff₀ (by positivity)] at q
    have f : dist c (central H).val ≤ r := by rwa [dist_comm,← mem_closedBall]
    have w := (center_dist_pos s H).trans_le f
    apply q.trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ p.le
    linarith only [f,w,mul_le_mul_of_nonneg_left j w.le]
  have t := d.lower s u l k b e v (y d u b (ball_subset_closedBall e))
  rw [Nat.sub_add_cancel (period_pos H),← quotient_modulus] at t
  apply le_of_mul_le_mul_left _ (dist_pos.mpr v)
  linarith only [t]

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
