module

public import MandelbrotArea.ShapeClearance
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
Logarithmic control on the scale of the inverse derivative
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

namespace Shape
variable {h F : ℂ → ℂ} {d ε T : ℝ} {G : ↑components}

public lemma oscillation (p : 0 < R) (o : 0 < B) (u : AnalyticOnNhd ℂ F (ball a R))
    (j : ∀ z ∈ ball a R, 1 ≤ B * ‖F z‖)
    (y : 1 < B * ‖F a‖) (e : 0 < ε) (l : ε ≤ 1)
    (b : dist x a ≤ R/2)
    (c : 4 * Real.log (B * ‖F a‖) * dist x a ≤ ε * R) :
    ‖F x - F a‖ ≤ 2*ε*‖F a‖ := by
  have r (z) (v : z ∈ ball a R) : 0 < ‖F z‖ :=
    pos_of_mul_pos_right (one_pos.trans_le (j z v)) o.le
  obtain ⟨h,i,_,w⟩ := u.exists_log (fun z v ↦ norm_pos_iff.mp (r z v))
  have d (z) (v : z ∈ ball a R) : Real.log (B * ‖F z‖) = Real.log B + (h z).re := by
    rw [Real.log_mul o.ne' (r z v).ne',w _ v,Complex.norm_exp,Real.log_exp]
  have m := mem_ball_self (x:=a) p
  have v := mem_ball.mpr (by linarith : dist x a < R)
  have q := from_real p (Real.log_pos y) (f := fun z ↦ h a - h z)
    (fun _ t ↦ analyticAt_const.sub (i _ t)) (sub_self _) (by
      intro z t
      have g := Real.log_nonneg (j z t)
      rw [d _ t] at g
      rw [Complex.sub_re,d _ m]
      linarith only [g]) v
  have k : ‖h x - h a‖ ≤ ε := by
    rw [norm_sub_rev]
    rw [dist_comm] at q
    apply q.trans
    rw [div_le_iff₀ (by linarith : 0 < R - dist x a)]
    linarith only [c,mul_le_mul_of_nonneg_left b e.le]
  have g := Complex.norm_exp_sub_one_le (k.trans l)
  rw [w _ v,w _ m,show Complex.exp (h x)-Complex.exp (h a) =
      (Complex.exp (h x-h a)-1)*Complex.exp (h a) by
        rw [sub_mul,one_mul,← Complex.exp_add,sub_add_cancel],norm_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [g,k]) (norm_nonneg _)

public lemma threshold (p : 0 < ε) (q : 0 < L) (j : 1 ≤ K) :
    ∃ B : ℝ, 2 ≤ B ∧ 4*L ≤ B ∧
      ∀ x : ℝ, B ≤ x → 4*Real.log (K*x)*L ≤ ε*x := by
  have k := one_pos.trans_le j
  have y := Real.isLittleO_log_id_atTop.bound (show 0 < ε/(4*K*L) by positivity)
  obtain ⟨B,b⟩ := eventually_atTop.mp y
  refine ⟨max (max 2 (4*L)) B,le_max_of_le_left (le_max_left _ _),
    le_max_of_le_left (le_max_right _ _),?_⟩
  intro x hx
  have t := (le_max_left _ _).trans hx
  have a : 2 ≤ x := (le_max_left _ _).trans t
  have z : x ≤ K*x := le_mul_of_one_le_left (by linarith) j
  have v := b (K*x) (((le_max_right _ _).trans hx).trans z)
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ K*x)),
    abs_of_nonneg (by linarith : 0 ≤ K*x),id_eq] at v
  have f : ε/(4*K*L) * (K*x) = ε*x/(4*L) := by field_simp
  rw [f,le_div_iff₀ (by positivity)] at v
  linarith only [v]

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
