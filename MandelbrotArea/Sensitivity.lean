module

public import MandelbrotArea.VisitGrowth
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Relative distortion between a center and an orbit with the same itinerary

These two differentials control where the next parameter disk is. The
first tracks the return value, the second tracks the dynamical scale.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Step

variable {W : Window} (A : Step W) {h : ℂ}

public lemma taylor (p : ‖h‖ < radius A.m) :
    ‖W.spine (A.s+h) 0 (A.m+1)-W.U A.s (A.m+1)*h‖ ≤
      2*‖h‖^2/(radius A.m)^2 := by
  by_cases e : h = 0
  · simp [e,A.land.finish]
  let G (z : ℂ) := W.spine (A.s+z*h) (z*0) (A.m+1)
  have pos := norm_pos_iff.mpr e
  have a (z : ℂ) : AnalyticAt ℂ G z :=
    (W.spine_entire _ _).comp ((analyticAt_const.add (analyticAt_id.mul analyticAt_const)).prod
      (analyticAt_id.mul analyticAt_const))
  have b (z : ℂ) (hz : ‖z‖ < radius A.m/‖h‖) : ‖G z‖ ≤ 1 := by
    apply A.land.bounded A.good
    · rw [norm_mul]; exact ((lt_div_iff₀ pos).mp hz).le
    · simpa using (radius_pos A.m).le
  have t := twice_schwarz ((one_lt_div pos).mpr p) a
    (by simpa only [G,zero_mul,add_zero] using A.land.finish) b
  have d : deriv G 0 = W.U A.s (A.m+1)*h := by
    rw [show deriv G 0 = W.tangent A.s (A.m+1) (h,0) from (W.dir _ _ _ _).deriv,linear_expand]
    simp only [mul_zero,add_zero,Window.U]
  rw [d,show G 1 = W.spine (A.s+h) 0 (A.m+1) by simp [G]] at t
  exact t.trans_eq (by rw [div_pow,div_div_eq_mul_div]; ring)

public lemma variation (p : ‖h‖ < radius A.m) :
    ‖W.V (A.s+h) (A.m+1)-W.V A.s (A.m+1)‖ ≤ 4*‖h‖/(radius A.m)^2 := by
  let G (s u : ℂ) := W.spine s u (A.m+1)
  have g (s : ℂ) (z : ℂ) : AnalyticAt ℂ (G s) z :=
    (W.spine_entire _ _).comp (analyticAt_const.prod analyticAt_id)
  have d (s : ℂ) : HasDerivAt (G s) (W.V s (A.m+1)) 0 := by
    simpa only [G,Window.V,mul_zero,add_zero,mul_one] using W.dir s (A.m+1) 0 1
  have l (u : ℂ) (hu : u ∈ ball (0:ℂ) (radius A.m)) :
      ‖G (A.s+h) u-G A.s u‖ ≤ 2/(radius A.m)*‖h‖ := by
    have q := (mem_ball_zero_iff.mp hu).le
    let f (z : ℂ) := G (A.s+z) u
    have diff (z : ℂ) : AnalyticAt ℂ f z :=
      (W.spine_entire _ _).comp ((analyticAt_const.add analyticAt_id).prod analyticAt_const)
    have maps : MapsTo f (ball 0 (radius A.m)) (closedBall (f 0) 2) := by
      intro z hz
      rw [mem_closedBall,dist_eq_norm]
      exact (norm_sub_le _ _).trans ((add_le_add
        (A.land.bounded A.good (mem_ball_zero_iff.mp hz).le q)
        (A.land.bounded A.good (show ‖(0:ℂ)‖ ≤ radius A.m by simpa using (radius_pos A.m).le)
          q)).trans_eq (by norm_num))
    have x := Complex.dist_le_div_mul_dist_of_mapsTo_ball
      (fun z _ ↦ (diff z).differentiableAt.differentiableWithinAt) maps (mem_ball_zero_iff.mpr p)
    simpa only [dist_eq_norm,f,add_zero,sub_zero] using x
  let D (z : ℂ) := G (A.s+h) z - G A.s z
  have maps : MapsTo D (ball 0 (radius A.m))
      (closedBall (D 0) (2*(2/radius A.m*‖h‖))) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (l z hz) (l 0 (mem_ball_self (radius_pos _))))
  have b := Complex.norm_deriv_le_div_of_mapsTo_ball
    (fun z _ ↦ ((g _ z).sub (g _ z)).differentiableAt.differentiableWithinAt) maps (radius_pos _)
  rw [((d (A.s+h)).sub (d A.s)).deriv] at b
  exact b.trans_eq (by ring)

end Step

end
end MandelbrotArea.Periods.Renorm
