module

public import MandelbrotArea.RadialGrowth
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
# Growth estimates at an arbitrary point of the disk

The upper estimate is sharp. For the lower estimate we only need
the disk inclusion of the quarter theorem at the appropriate radius.
-/

open Filter Set Metric Function
open scoped ComplexConjugate InnerProductSpace
open scoped Topology Real

namespace MandelbrotArea.Univalent
noncomputable section

variable {f : ℂ → ℂ} {u z : ℂ} {r : ℝ}
    (a : AnalyticOnNhd ℂ f (ball 0 1)) (ni : InjOn f (ball 0 1))

private lemma majorant {t : ℝ} (b : t < 1) (A : ℝ) :
    HasDerivAt (fun s ↦ A*s/(1-s)^2) (A*(1+t)/(1-t)^3) t := by
  have p : 0 < 1-t := by linarith
  apply (((hasDerivAt_id' t).const_mul A).fun_div
    (((hasDerivAt_id' t).const_sub 1).fun_pow 2) (pow_ne_zero _ p.ne')).congr_deriv
  push_cast
  field_simp
  ring

include a ni

public lemma along (hu : ‖u‖ = 1) (l : 0 ≤ r) (h : r < 1) :
    ‖f (u*r)-f 0‖ ≤ ‖deriv f 0‖*r/(1-r)^2 := by
  let P := fun t : ℝ ↦ f (u*t)-f 0
  let B := fun t : ℝ ↦ ‖deriv f 0‖*t/(1-t)^2
  have d (t : ℝ) (ht : t ∈ Icc 0 r) :
      HasDerivAt P (deriv f (u*t)*u) t :=
    (radial_deriv u (a _ (mem_ball_zero_iff.mpr
      ((ray_norm hu ht.1).trans_lt (ht.2.trans_lt h))))).sub_const _
  have b (t : ℝ) (ht : t ∈ Icc 0 r) :
      HasDerivAt B (‖deriv f 0‖*(1+t)/(1-t)^3) t := majorant (ht.2.trans_lt h) _
  have t := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := P) (B := B) (a := 0) (b := r)
    (fun x hx ↦ (d x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (d x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    (by simp [P,B]) (fun x hx ↦ (b x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (b x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    (fun x hx ↦ by
      rw [norm_mul,hu,mul_one]
      exact derivative_radial a ni hu hx.1 (hx.2.trans h))
  exact t (right_mem_Icc.mpr l)

public theorem growth (h : ‖z‖ < 1) :
    ‖f z-f 0‖ ≤ ‖deriv f 0‖*‖z‖/(1-‖z‖)^2 := by
  by_cases k : z = 0
  · simp [k]
  let u := z/(‖z‖:ℂ)
  have hu : ‖u‖ = 1 := by simp [u,div_self (norm_ne_zero_iff.mpr k)]
  have m : u*‖z‖ = z := div_mul_cancel₀ _ (by simp [k])
  simpa only [m] using along a ni hu (norm_nonneg z) h

public theorem lower (h : ‖z‖ < 1) :
    ‖z‖*‖deriv f 0‖/4 ≤ ‖f z-f 0‖ := by
  by_contra! l
  have b : ball (0:ℂ) ‖z‖ ⊆ ball 0 1 := ball_subset_ball h.le
  have sub := koebe_quarter' (a.mono b) (ni.mono b)
  obtain ⟨w,hw,e⟩ := sub (show f z ∈ _ from mem_ball.mpr (by rwa [dist_eq_norm]))
  have k := ni (b hw) (mem_ball_zero_iff.mpr h) e
  rw [k] at hw
  exact lt_irrefl _ (mem_ball_zero_iff.mp hw)

end
end MandelbrotArea.Univalent
