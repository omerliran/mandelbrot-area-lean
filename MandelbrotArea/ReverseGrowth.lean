module

public import MandelbrotArea.PickGrowth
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
# Recenter the sharp derivative estimate

Both inequalities are expressed using the derivative at the chosen
point. They apply without any control on the size of the image.
-/

open Set Filter Metric Function
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.Univalent
noncomputable section

public lemma recentered {f : ℂ → ℂ} (a : AnalyticOnNhd ℂ f (ball 0 1))
    (ni : InjOn f (ball 0 1)) {z : ℂ} (l : ‖z‖ < 1) :
    (1-‖z‖)*‖f 0-f z‖ ≤ ‖deriv f z‖*(1+‖z‖)*‖z‖ ∧
    (1-‖z‖)*‖deriv f 0‖ ≤ ‖deriv f z‖*(1+‖z‖)^3 := by
  have m : AnalyticOnNhd ℂ (mobius z) (ball 0 1) :=
    fun w hw ↦ (contDiffAt_mobius (n := ⊤) l (mem_ball_zero_iff.mp hw)).analyticAt
  have b : AnalyticOnNhd ℂ (f ∘ mobius z) (ball 0 1) :=
    fun w hw ↦ (a _ (mapsTo_mobius l hw)).comp (m _ hw)
  have i := ni.comp (injOn_mobius l) (mapsTo_mobius l)
  have d (w : ℂ) (h : ‖w‖ < 1) := deriv_comp w
    (a _ (mapsTo_mobius l (mem_ball_zero_iff.mpr h))).differentiableAt
    (m w (mem_ball_zero_iff.mpr h)).differentiableAt
  have v : ‖(‖z‖^2-1:ℂ)‖ = (1-‖z‖)*(1+‖z‖) := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by nlinarith [norm_nonneg z])]
    ring
  have e := d 0 (by simp)
  rw [mobius_zero,deriv_mobius_zero l] at e
  have p := sub_pos.mpr l
  have q : 0 < 1+‖z‖ := by positivity
  constructor
  · have t := growth b i l
    rw [e,norm_mul,v,comp_apply,comp_apply,mobius_zero,mobius_self] at t
    field_simp at t
    linarith
  · have t := derivative_upper b i l
    rw [e,d z l,norm_mul,norm_mul,v,mobius_self,deriv_mobius_self l,norm_inv,v] at t
    field_simp at t
    linarith

public theorem reverse_growth {f : ℂ → ℂ} (a : AnalyticOnNhd ℂ f (ball 0 1))
    (ni : InjOn f (ball 0 1)) {z : ℂ} (l : ‖z‖ < 1) :
    (1-‖z‖)*‖f 0-f z‖ ≤ 2*‖deriv f z‖ ∧
    (1-‖z‖)*‖deriv f 0‖ ≤ 8*‖deriv f z‖ := by
  obtain ⟨t,u⟩ := recentered a ni l
  constructor
  · have h : (1+‖z‖)*‖z‖ ≤ 2 := by nlinarith [norm_nonneg z]
    linarith [mul_le_mul_of_nonneg_left h (norm_nonneg (deriv f z))]
  · have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖z‖) (show 1+‖z‖ ≤ 2 by linarith) 3
    linarith [mul_le_mul_of_nonneg_left h (norm_nonneg (deriv f z))]

end
end MandelbrotArea.Univalent
