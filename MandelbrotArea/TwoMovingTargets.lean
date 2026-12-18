module

public import MandelbrotArea.CenterCompanion
public import MandelbrotArea.TransportSlope
public import MandelbrotArea.LogarithmicLift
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
# The derivative difference at a crossing of two graphs

Compare both graphs to the same pair of moving targets. The
derivatives of those targets cancel at the crossing.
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

namespace Graphs
variable {X Y : ℂ → ℂ}

@[expose] public def relative (f X Y : ℂ → ℂ) (z : ℂ) := (f z-X z)/(Y z-X z)

public lemma relative_estimate (u : AnalyticOnNhd ℂ f (ball c R)) (p : 0 < R)
    (a : AnalyticOnNhd ℂ X (ball c R)) (b : AnalyticOnNhd ℂ Y (ball c R))
    (h : ∀ z ∈ ball c R, Y z ≠ X z)
    (l : ∀ z ∈ ball c R, f z ≠ X z) (r : ∀ z ∈ ball c R, f z ≠ Y z) :
    R * ‖deriv (relative f X Y) c‖ ≤
      1056 * ‖relative f X Y c‖ * (|Real.log ‖relative f X Y c‖| + 12) := by
  have d (z) (t : z ∈ ball c R) := sub_ne_zero.mpr (h z t)
  exact Schottky.schottky (fun z t ↦
    ((u z t).sub (a z t)).div ((b z t).sub (a z t)) (d z t)) p
    (fun z t ↦ div_ne_zero (sub_ne_zero.mpr (l z t)) (d z t))
    (fun z t k ↦ r z t (sub_left_inj.mp ((div_eq_one_iff_eq (d z t)).mp k)))

public lemma slope (p : 0 < R) (u : AnalyticOnNhd ℂ g (ball c R)) (e : g c = c)
    (a : AnalyticOnNhd ℂ X (ball c R)) (b : AnalyticOnNhd ℂ Y (ball c R))
    (h : ∀ z ∈ ball c R, Y z ≠ X z)
    (l : ∀ z ∈ ball c R, z ≠ X z) (r : ∀ z ∈ ball c R, z ≠ Y z)
    (v : ∀ z ∈ ball c R, g z ≠ X z) (w : ∀ z ∈ ball c R, g z ≠ Y z) :
    R * ‖1-deriv g c‖ ≤ 2112 * dist c (X c) *
      (|Real.log (dist c (X c) / dist (Y c) (X c))|+12) := by
  have y := mem_ball_self (x:=c) p
  have j := sub_ne_zero.mpr (h c y)
  have s := relative_estimate analyticOnNhd_id p a b h l r
  have t := relative_estimate u p a b h v w
  have m : deriv (relative id X Y) c - deriv (relative g X Y) c =
      (1-deriv g c)/(Y c-X c) := by
    have k := (a c y).differentiableAt.hasDerivAt
    have f := (b c y).differentiableAt.hasDerivAt.fun_sub k
    unfold relative
    rw [(((hasDerivAt_id c).fun_sub k).fun_div f j).deriv,
      ((((u c y).differentiableAt.hasDerivAt).fun_sub k).fun_div f j).deriv,e,id_eq]
    field_simp
    ring
  have z := (mul_le_mul_of_nonneg_left (norm_sub_le (deriv (relative id X Y) c)
    (deriv (relative g X Y) c)) p.le)
  rw [m,norm_div,mul_add] at z
  have k := z.trans (add_le_add s t)
  simp only [relative,e,norm_div] at k
  simp only [dist_eq_norm]
  generalize D : |Real.log (‖c-X c‖ / ‖Y c-X c‖)| + 12 = P at *
  have d := norm_pos_iff.mpr j
  field_simp at k
  linarith only [k]

end Graphs

end
end MandelbrotArea.Periods.Renorm.Visits
