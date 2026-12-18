module

public import MandelbrotArea.PrecriticalBuffer
public import MandelbrotArea.LogVariation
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
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Transferring an upper bound under two omitted values

The logarithmic derivative estimate still gives uniform control
when the initial modulus is arbitrarily close to zero.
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

public lemma omitted_bound (a : AnalyticOnNhd ℂ f (ball c R)) (p : 0 < R)
    (l : ∀ t ∈ ball c R, f t ≠ 0) (u : ∀ t ∈ ball c R, f t ≠ 1)
    (b : 1 ≤ B) (e : ‖f c‖ ≤ B) (s : x ∈ ball c (safe R)) :
    ‖f x‖ ≤ 3*B^2 := by
  obtain ⟨L,y,_,v⟩ := a.exists_log l
  have t := slow y p (fun z hz ↦ by rw [← v z hz]; exact u z hz) s
  have d := Complex.abs_re_le_norm (L x-L c)
  rw [Complex.sub_re] at d
  rw [v c (mem_ball_self p),Complex.norm_exp] at e
  have j := Real.log_le_log (Real.exp_pos _) e
  rw [Real.log_exp] at j
  have h : (L x).re ≤ 1 + (Real.log B + Real.log B) := by
    have m := Real.log_nonneg b
    rcases le_total (L c).re 0 with k|k
    · rw [abs_of_nonpos k] at t
      linarith only [t,d,le_abs_self ((L x).re-(L c).re),k,m]
    rw [abs_of_nonneg k] at t
    linarith only [t,d,le_abs_self ((L x).re-(L c).re),j,m]
  rw [v x (safe_sub p s),Complex.norm_exp]
  apply (Real.exp_le_exp.mpr h).trans
  have q := one_pos.trans_le b
  rw [Real.exp_add,Real.exp_add,Real.exp_log q,sq]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (by positivity)

public lemma precritical_transfer {X Y : ℂ → ℂ} (p : 0 < R)
    (s : Schottky.clear c R n) (u : Schottky.Pull c R n g)
    (v : Schottky.Pull c R j X) (w : Schottky.Pull c R k Y)
    (m : j < k) (l : k ≤ n) (b : 1 ≤ B)
    (a : dist (g c) (X c) ≤ B * dist (Y c) (X c)) (t : x ∈ ball c (safe R)) :
    dist (g x) (X x) ≤ 3*B^2 * dist (Y x) (X x) := by
  have d (z) (h : z ∈ ball c R) : Y z ≠ X z := by
    intro e
    exact Schottky.depth_lt s h m l (v.ends _ h) (by rw [← e]; exact w.ends _ h)
  have e (z) (h : z ∈ ball c R) : g z ≠ X z := by
    intro r
    exact Schottky.depth_lt s h (m.trans_le l) le_rfl (v.ends _ h)
      (by rw [← r]; exact u.ends _ h)
  by_cases r : g c = Y c
  · have z : g x = Y x := by
      rcases l.eq_or_lt with y|y
      · subst k
        exact u.unique w s le_rfl (mem_ball_self p) r (safe_sub p t)
      exact (Schottky.depth_lt s (mem_ball_self p) y le_rfl (w.ends _ (mem_ball_self p))
        (by rw [← r]; exact u.ends _ (mem_ball_self p))).elim
    rw [z]
    exact le_mul_of_one_le_left dist_nonneg (by nlinarith)
  have q := u.distinct w s le_rfl l p r
  have y (z) (h : z ∈ ball c R) := sub_ne_zero.mpr (d z h)
  have a₁ : AnalyticOnNhd ℂ (Graphs.relative g X Y) (ball c R) :=
    fun z h ↦ ((u.ana z h).sub (v.ana z h)).div ((w.ana z h).sub (v.ana z h)) (y z h)
  have z := omitted_bound a₁ p
    (fun z h ↦ div_ne_zero (sub_ne_zero.mpr (e z h)) (y z h))
    (fun z h i ↦ q z h (sub_left_inj.mp ((div_eq_one_iff_eq (y z h)).mp i))) b
    (by rw [Graphs.relative,norm_div,div_le_iff₀ (norm_pos_iff.mpr (y _ (mem_ball_self p))),
          ← dist_eq_norm,← dist_eq_norm]; exact a) t
  rwa [Graphs.relative,norm_div,div_le_iff₀ (norm_pos_iff.mpr (y _ (safe_sub p t))),
    ← dist_eq_norm,← dist_eq_norm] at z

end
end MandelbrotArea.Periods.Renorm.Visits
