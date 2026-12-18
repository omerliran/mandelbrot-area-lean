module

public import Ray.Koebe.Koebe
public import Ray.Koebe.Bieberbach
public import Ray.Schwarz.Mobius
public import Ray.Dynamics.Multiple
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The pre-Schwarzian estimate on the unit disk

Apply the second coefficient bound at the origin after a disk
automorphism. We keep the sharp factor (4+2r)/(1-r²).
-/

open Filter Set Metric Function
open scoped ComplexConjugate InnerProductSpace
open scoped Topology Real

namespace MandelbrotArea.Univalent
noncomputable section

variable {f g : ℂ → ℂ} {z : ℂ}

public lemma second_comp (a : AnalyticAt ℂ f (g z)) (b : AnalyticAt ℂ g z) :
    deriv (deriv (f ∘ g)) z =
      deriv (deriv f) (g z) * (deriv g z)^2 + deriv f (g z)*deriv (deriv g) z := by
  have t : deriv (f ∘ g) =ᶠ[𝓝 z] fun w ↦ deriv f (g w)*deriv g w := by
    filter_upwards [b.eventually_analyticAt,b.continuousAt.tendsto.eventually a.eventually_analyticAt]
      with w h j
    exact deriv_comp w j.differentiableAt h.differentiableAt
  have w := ((a.deriv.differentiableAt.hasDerivAt.comp z
    b.differentiableAt.hasDerivAt).fun_mul b.deriv.differentiableAt.hasDerivAt)
  simp only [comp_apply] at w
  rw [t.deriv_eq,w.deriv]
  ring

public lemma bieberbach_ratio (a : AnalyticOnNhd ℂ f (ball 0 1)) (ni : InjOn f (ball 0 1)) :
    ‖deriv (deriv f) 0 / deriv f 0‖ ≤ 4 := by
  have z : (0:ℂ) ∈ ball 0 1 := by simp
  have n := ni.deriv_ne_zero isOpen_ball z (a 0 z)
  let h := fun w ↦ (f w-f 0)/deriv f 0
  have b : AnalyticOnNhd ℂ h (ball 0 1) :=
    fun w hw ↦ ((a w hw).fun_sub (analyticAt_const (v := f 0))).div_const
  have i : InjOn h (ball 0 1) := by
    intro x hx y hy e
    exact ni hx hy (sub_left_injective ((div_left_inj' n).mp e))
  have d : deriv h = fun w ↦ deriv f w/deriv f 0 := by
    funext w
    rw [show h = _ from rfl,deriv_div_const,deriv_sub_const_fun]
  have t := bieberbach b i (by simp [h]) (by rw [d]; exact div_self n)
  rw [d,deriv_div_const] at t
  exact t

public lemma second_mobius (hz : ‖z‖ < 1) :
    deriv (deriv (mobius z)) 0 = (‖z‖^2-1:ℂ) * (2*conj z) := by
  have e : deriv (mobius z) =ᶠ[𝓝 0] fun w ↦ (‖z‖^2-1:ℂ) / (1-conj z*w)^2 := by
    filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with w hw
    exact deriv_mobius hz (mem_ball_zero_iff.mp hw)
  rw [e.deriv_eq]
  have d := (hasDerivAt_const (0:ℂ) (‖z‖^2-1:ℂ)).div
    ((((hasDerivAt_id' (0:ℂ)).const_mul (conj z)).const_sub 1).fun_pow 2) (by norm_num)
  simp only [Pi.div_def] at d
  rw [d.deriv]
  norm_num

public theorem pre_schwarzian (a : AnalyticOnNhd ℂ f (ball 0 1)) (ni : InjOn f (ball 0 1))
    (hz : ‖z‖ < 1) :
    (1-‖z‖^2) * ‖deriv (deriv f) z‖ ≤ (4+2*‖z‖)*‖deriv f z‖ := by
  have m : AnalyticOnNhd ℂ (mobius z) (ball 0 1) :=
    fun w hw ↦ (contDiffAt_mobius (n := ⊤) hz (mem_ball_zero_iff.mp hw)).analyticAt
  have b : AnalyticOnNhd ℂ (f ∘ mobius z) (ball 0 1) :=
    fun w hw ↦ (a _ (mapsTo_mobius hz hw)).comp (m _ hw)
  have h := bieberbach_ratio b (ni.comp (injOn_mobius hz) (mapsTo_mobius hz))
  have l := mem_ball_zero_iff.mpr hz
  have ne := ni.deriv_ne_zero isOpen_ball l (a _ l)
  have t := m 0 (mem_ball_self one_pos)
  have u : AnalyticAt ℂ f (mobius z 0) := by rw [mobius_zero]; exact a _ l
  rw [second_comp u t,deriv_comp _ u.differentiableAt t.differentiableAt,
    mobius_zero,second_mobius hz,deriv_mobius_zero hz] at h
  have w : ‖z‖^2 < 1 := pow_lt_one₀ (norm_nonneg _) hz (by decide)
  have v : ‖(‖z‖^2-1:ℂ)‖ = 1-‖z‖^2 := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by linarith)]
    ring
  have k : (‖z‖^2-1:ℂ) ≠ 0 := norm_pos_iff.mp (by rw [v]; linarith)
  rw [show (deriv (deriv f) z*(‖z‖^2-1:ℂ)^2 + deriv f z*((‖z‖^2-1:ℂ)*(2*conj z))) /
      (deriv f z*(‖z‖^2-1:ℂ)) =
      (‖z‖^2-1:ℂ)*deriv (deriv f) z/deriv f z + 2*conj z by
    field_simp] at h
  have j := norm_sub_le ((‖z‖^2-1:ℂ)*deriv (deriv f) z/deriv f z + 2*conj z) (2*conj z)
  rw [add_sub_cancel_right,norm_div,norm_mul,v,norm_mul (2:ℂ),Complex.norm_conj,
    show ‖(2:ℂ)‖ = 2 by norm_num] at j
  exact (div_le_iff₀ (norm_pos_iff.mpr ne)).mp (by linarith)

end
end MandelbrotArea.Univalent
