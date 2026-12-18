module

public import MandelbrotArea.RamifiedReach
public import MandelbrotArea.ContactEscape
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Lower Harnack control of a positive real part
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}

public lemma right_bound (h : AnalyticOnNhd ℂ f (ball c R))
    (w : ∀ t ∈ ball c R, 0 < (f t).re) (v : z ∈ ball c R) :
    ‖f z‖ ≤ (1+2*dist c z/(R-dist c z)) * ‖f c‖ := by
  have l : dist c z < R := by rwa [mem_ball,dist_comm] at v
  have p := dist_nonneg.trans_lt l
  have m := Complex.re_le_norm (f c)
  have b := (w _ (mem_ball_self p)).trans_le m
  have u : AnalyticOnNhd ℂ (fun x ↦ f c - f x) (ball c R) :=
    fun _ q ↦ analyticAt_const.sub (h _ q)
  have t := Visits.from_real p b u (sub_self _) (by
    intro x q; rw [Complex.sub_re]; linarith only [w x q,m]) v
  have r := norm_sub_le (f c) (f c - f z)
  rw [sub_sub_cancel] at r
  apply r.trans
  rw [add_mul,one_mul,div_mul_eq_mul_div,mul_right_comm (2:ℝ) (dist c z)]
  exact add_le_add le_rfl t

public lemma lower_control (h : AnalyticOnNhd ℂ f (ball c R))
    (w : ∀ t ∈ ball c R, 0 < (f t).re) (v : z ∈ ball c R)
    (e : f z = (A:ℂ)) :
    (f c).re ≤ (1+2*dist c z/(R-dist c z))*A := by
  have d (x) (q : x ∈ ball c R) : f x ≠ 0 := by
    intro b
    have i := w x q
    rw [b,Complex.zero_re] at i
    exact lt_irrefl _ i
  have a := w _ v
  rw [e,Complex.ofReal_re] at a
  have u : AnalyticOnNhd ℂ (fun t ↦ (f t)⁻¹) (ball c R) :=
    fun t q ↦ (h _ q).inv (d t q)
  have y := right_bound u (by
    intro x q; rw [Complex.inv_re]
    exact div_pos (w _ q) (Complex.normSq_pos.mpr (d x q))) v
  rw [e,norm_inv,norm_inv,Complex.norm_real,Real.norm_of_nonneg a.le] at y
  have o := norm_pos_iff.mpr (d c (mem_ball_self (dist_nonneg.trans_lt (mem_ball.mp v))))
  rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ a o,one_mul] at y
  exact (Complex.re_le_norm _).trans y

public theorem lower_norm (h : AnalyticOnNhd ℂ f (ball c R))
    (w : ∀ t ∈ ball c R, f t ≠ 0) (l : ∀ t ∈ ball c R, ‖f t‖ < K)
    (v : z ∈ ball c R) :
    Real.log K - Real.log ‖f c‖ ≤
      (1+2*dist c z/(R-dist c z))*(Real.log K - Real.log ‖f z‖) := by
  obtain ⟨g,m,_,e⟩ := h.exists_log w
  have b (x) (t : x ∈ ball c R) : Real.log ‖f x‖ = (g x).re := by
    rw [e _ t,Complex.norm_exp,Real.log_exp]
  have t := mem_ball_self (x := c) (dist_nonneg.trans_lt (mem_ball.mp v))
  let a := Real.log K - Real.log ‖f z‖
  let y (x : ℂ) := (a:ℂ) + g z - g x
  have j : AnalyticOnNhd ℂ y (ball c R) := fun _ q ↦ analyticAt_const.sub (m _ q)
  have r (x) (u : x ∈ ball c R) :
      (y x).re = Real.log K - Real.log ‖f x‖ := by
    simp only [y,a,Complex.sub_re,Complex.add_re,Complex.ofReal_re,b _ v,b _ u];ring
  rw [← r _ t]
  refine lower_control j ?_ v (show y z = (a:ℂ) by simp [y])
  intro x u
  rw [r x u]
  exact sub_pos.mpr (Real.log_lt_log (norm_pos_iff.mpr (w _ u)) (l _ u))

end
end MandelbrotArea.Periods.Ramified
