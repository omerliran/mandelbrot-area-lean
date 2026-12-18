module

public import MandelbrotArea.TargetChart
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Derivative bound using the position of the critical point in the target

For a return with nonescaping critical point a single depth estimate
suffices. Neither the full filled set nor its image needs to stay in a
smaller concentric disk. The exponent accounts for both possibilities
in the estimate for the inclusion map.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


private lemma boundary_arithmetic {p d f u t : ℝ}
    (d₀ : 0 ≤ d) (f₀ : 0 < f) (u₀ : 0 ≤ u) (t₀ : 0 ≤ t)
    (l : t^3*u ≤ 16*f) (a : t*p ≤ 2*u) (b : t*(d*f^2) ≤ 8*u) :
    2*p*d*t^8 ≤ 8192 := by
  have v := mul_le_mul a b (by positivity) (by positivity)
  have w := mul_le_mul_of_nonneg_right v (pow_nonneg t₀ 6)
  have r := pow_le_pow_left₀ (by positivity) l 2
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos f₀)).mp
  linarith

namespace Charts
variable {c : ℂ} {n : ℕ} {U V : Set ℂ} {φ ψ : ℂ → ℂ}
    (h : Charts c n U V φ ψ) (s : U ⊆ V)
include h s

public lemma inclusion_center : ψ (inclusion φ ψ 0) = 0 :=
  (h.inclusion_comp s center_mem).trans h.center

public lemma boundary_case (b : (1-‖inclusion φ ψ 0‖)^3 ≤ 16*‖deriv (inclusion φ ψ) 0‖) :
    ‖dyn c (n+1)‖ * (1-‖inclusion φ ψ 0‖)^8 ≤ 8192 := by
  have t : ‖inclusion φ ψ 0‖ < 1 := mem_ball_zero_iff.mp (h.inclusion_maps s center_mem)
  have e := congrArg norm (h.inclusion_deriv s)
  rw [norm_mul] at e
  obtain ⟨p,d⟩ := Univalent.reverse_growth h.target.analytic h.target.bij.injOn t
  rw [h.inclusion_center s,h.value,sub_zero] at p
  rw [h.derivative,norm_mul,norm_pow] at d
  rw [dyn_succ,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
  apply boundary_arithmetic (norm_nonneg _) (norm_pos_iff.mpr
    (h.source.bij.injOn.deriv_ne_zero isOpen_ball center_mem (h.source.analytic _ center_mem)))
    (norm_nonneg _) (sub_nonneg.mpr t.le) _ p d
  rw [e]
  linarith [mul_le_mul_of_nonneg_right b (norm_nonneg (deriv ψ (inclusion φ ψ 0)))]

public theorem target_bound (p : 0 ∈ filled ((quad c)^[n+1]) U)
    (k : IsCompact (filled ((quad c)^[n+1]) U)) :
    ‖dyn c (n+1)‖ * (1-‖inclusion φ ψ 0‖)^8 ≤ 8192 := by
  obtain ⟨z,l,zf,m⟩ := h.extreme p k
  rcases le_total (1+‖inclusion φ ψ 0‖) (2*‖z‖^2) with e|e
  · exact h.boundary_case s (h.edge s l zf m e)
  obtain ⟨w,hw,q,_,u⟩ := h.maximum p k
  have r : ‖inclusion φ ψ 0‖ < 1 := mem_ball_zero_iff.mp (h.inclusion_maps s center_mem)
  have a := sub_nonneg.mpr r.le
  have d : 1-‖inclusion φ ψ 0‖ ≤ 2*(1-‖w‖^2) := by
    linarith [pow_le_pow_left₀ (norm_nonneg _) (m w hw q) 2]
  have t : (1-‖inclusion φ ψ 0‖)^8 ≤ 4*(1-‖w‖^2)^2 := by
    refine (pow_le_pow_of_le_one a (by simp) (show 2 ≤ 8 by decide)).trans ?_
    linarith [pow_le_pow_left₀ a d 2]
  linarith [mul_le_mul_of_nonneg_left t (norm_nonneg (dyn c (n+1)))]

public theorem target_point {z : ℂ} (l : z ∈ disk) (e : ψ z = 0)
    (p : 0 ∈ filled ((quad c)^[n+1]) U)
    (k : IsCompact (filled ((quad c)^[n+1]) U)) :
    ‖dyn c (n+1)‖ * (1-‖z‖)^8 ≤ 8192 := by
  have v := h.target.bij.injOn l (h.inclusion_maps s center_mem) (e.trans (h.inclusion_center s).symm)
  rw [v]
  exact h.target_bound s p k

end Charts

end
end MandelbrotArea.Periods.Renorm
