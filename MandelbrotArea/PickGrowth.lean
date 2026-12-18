module

public import MandelbrotArea.KoebeGrowth
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Growth of analytic injections into the disk

Use the Koebe function with its pole on the ray through the value being
estimated. This lets the distance from the edge appear at both points.
-/

open Set Filter Metric Function
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.Univalent
noncomputable section

private def slit (v w : ℂ) := w/(1-v*w)^2

variable {v z : ℂ} (hv : ‖v‖ = 1)

include hv in
private lemma lower_den (l : ‖z‖ < 1) : 1-‖z‖ ≤ ‖1-v*z‖ ∧ 1-v*z ≠ 0 := by
  have a := norm_sub_norm_le 1 (v*z)
  rw [norm_one,norm_mul,hv,one_mul] at a
  exact ⟨a,norm_pos_iff.mp ((sub_pos.mpr l).trans_le a)⟩

include hv in
private lemma slit_analytic : AnalyticOnNhd ℂ (slit v) (ball 0 1) := by
  intro z hz
  exact analyticAt_id.fun_div
    ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).pow 2)
    (pow_ne_zero _ (lower_den hv (mem_ball_zero_iff.mp hz)).2)

include hv in
private lemma slit_inj : InjOn (slit v) (ball 0 1) := by
  intro x hx y hy e
  have k := mem_ball_zero_iff.mp hx
  have l := mem_ball_zero_iff.mp hy
  have h := (div_eq_div_iff (pow_ne_zero 2 (lower_den hv k).2)
    (pow_ne_zero 2 (lower_den hv l).2)).mp e
  have a : 1-v^2*x*y ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have t := congrArg norm he
    rw [norm_one,norm_mul,norm_mul,norm_pow,hv,one_pow,one_mul] at t
    nlinarith [norm_nonneg x]
  exact sub_eq_zero.mp ((mul_eq_zero.mp
    (show (x-y)*(1-v^2*x*y) = 0 by linear_combination h)).resolve_right a)

include hv in
private lemma slit_bounds (l : ‖z‖ < 1) :
    ‖slit v z‖ ≤ ‖z‖/(1-‖z‖)^2 ∧ ‖deriv (slit v) z‖ ≤ 2/(1-‖z‖)^3 := by
  have ⟨m,b⟩ := lower_den hv l
  have p := sub_pos.mpr l
  have d : HasDerivAt (slit v) ((1+v*z)/(1-v*z)^3) z := by
    apply ((hasDerivAt_id' z).fun_div
      ((((hasDerivAt_id' z).const_mul v).const_sub 1).fun_pow 2) (pow_ne_zero _ b)).congr_deriv
    push_cast
    field_simp
    ring
  constructor
  · rw [slit,norm_div,norm_pow]
    exact div_le_div₀ (norm_nonneg _) le_rfl (by positivity) (pow_le_pow_left₀ p.le m _)
  rw [d.deriv,norm_div,norm_pow]
  apply div_le_div₀ (by norm_num) _ (by positivity) (pow_le_pow_left₀ p.le m _)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,hv,norm_one]
  linarith

private lemma choose_slit (z : ℂ) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ‖slit v z‖ = ‖z‖/(1-‖z‖)^2 := by
  by_cases e : z = 0
  · exact ⟨1,norm_one,by simp [slit,e]⟩
  refine ⟨conj z/‖z‖,by simp [div_self (norm_ne_zero_iff.mpr e)],?_⟩
  have h : conj z/(‖z‖:ℂ)*z = ‖z‖ := by
    rw [div_mul_eq_mul_div,Complex.conj_mul',sq]
    exact mul_div_cancel_right₀ _ (by simp [e])
  rw [slit,h,norm_div,norm_pow,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]

public theorem pick_growth {g : ℂ → ℂ} (a : AnalyticOnNhd ℂ g (ball 0 1))
    (j : InjOn g (ball 0 1)) (m : MapsTo g (ball 0 1) (ball 0 1)) (l : ‖z‖ < 1) :
    ‖g z‖/(1-‖g z‖)^2 ≤ ‖g 0‖/(1-‖g 0‖)^2 +
      (2/(1-‖g 0‖)^3)*‖deriv g 0‖*‖z‖/(1-‖z‖)^2 := by
  obtain ⟨v,b,e⟩ := choose_slit (g z)
  have k := slit_analytic b
  have d : AnalyticOnNhd ℂ (slit v ∘ g) (ball 0 1) :=
    fun x hx ↦ (k _ (m hx)).comp (a x hx)
  have t := growth d ((slit_inj b).comp j m) l
  rw [deriv_comp _ (k _ (m (mem_ball_self one_pos))).differentiableAt
    (a _ (mem_ball_self one_pos)).differentiableAt,norm_mul,comp_apply,comp_apply] at t
  obtain ⟨f,u⟩ := slit_bounds b (mem_ball_zero_iff.mp (m (mem_ball_self one_pos)))
  rw [← e]
  have r := (norm_sub_norm_le (slit v (g z)) (slit v (g 0))).trans t
  exact (sub_le_iff_le_add'.mp r).trans (add_le_add f (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right u (norm_nonneg _))
      (norm_nonneg _)) (sq_nonneg _)))

private lemma edge_arithmetic {a b x r : ℝ} (a₀ : 0 ≤ a) (a₁ : a < 1)
    (b₀ : 0 ≤ b) (x₀ : 0 ≤ x) (xr : x ≤ r) (r₁ : r < 1)
    (edge : 1+a ≤ 2*r^2)
    (t : r^2/(1-r^2)^2 ≤ a/(1-a)^2+(2/(1-a)^3)*b*x/(1-x)^2) :
    (1-a)^3 ≤ 16*b := by
  have r₀ := x₀.trans xr
  have s := sub_pos.mpr a₁
  have h := sub_pos.mpr (xr.trans_lt r₁)
  have k := sub_pos.mpr (pow_lt_one₀ r₀ r₁ (by decide : 2 ≠ 0))
  rw [div_le_iff₀ (sq_pos_of_pos k),add_mul] at t
  have f : a/(1-a)^2*(1-r^2)^2 ≤ a/4 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have v := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ k.le
      (show 1-r^2 ≤ (1-a)/2 by linarith) 2) a₀
    linarith
  have u : (2/(1-a)^3)*b*x/(1-x)^2*(1-r^2)^2 ≤ (2/(1-a)^3)*b*4 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have e : (1-r^2)^2 ≤ 4*(1-x)^2 := by
      nlinarith [pow_le_pow_left₀ k.le (show 1-r^2 ≤ 2*(1-x) by nlinarith) 2]
    calc
      _ = 2/(1-a)^3*b*(x*(1-r^2)^2) := by ring
      _ ≤ 2/(1-a)^3*b*(4*(1-x)^2) := mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (sq_nonneg _) ((xr.trans r₁.le))).trans e) (by positivity)
      _ = _ := by ring
  have y : 1/2 ≤ 2/(1-a)^3*b*4 := by linarith
  field_simp at y
  linarith

/-- If x is no farther than r from zero but |g(x)| is r²,
a small derivative forces r² to be well inside the disk. -/
public theorem edge {g : ℂ → ℂ} (a : AnalyticOnNhd ℂ g (ball 0 1))
    (j : InjOn g (ball 0 1)) (m : MapsTo g (ball 0 1) (ball 0 1))
    {x : ℂ} {r : ℝ} (xr : ‖x‖ ≤ r) (r₁ : r < 1)
    (e : ‖g x‖ = r^2) (edge : 1+‖g 0‖ ≤ 2*r^2) :
    (1-‖g 0‖)^3 ≤ 16*‖deriv g 0‖ := by
  have t := pick_growth a j m (xr.trans_lt r₁)
  rw [e] at t
  exact edge_arithmetic (norm_nonneg _) (mem_ball_zero_iff.mp (m (mem_ball_self one_pos)))
    (norm_nonneg _) (norm_nonneg _) xr r₁ edge t

end
end MandelbrotArea.Univalent
