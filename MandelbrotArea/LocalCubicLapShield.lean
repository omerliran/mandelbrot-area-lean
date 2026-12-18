module

public import MandelbrotArea.LocalCubicLapRound
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Every full lap stays separated from all precritical points
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Laps
open Rate ReturnJet
variable {p w : ℂ} {U V : Set ℂ} {φ ψ f g : ℂ → ℂ}

public lemma all_laps (h : Pull c p n U V φ ψ w) (r : (quad c)^[i] x = 0)
    (t : T < 1) (b : 2*‖w‖ ≤ T*(1+‖w‖^2)) (k : ℕ) :
    (1-T)^2 * ‖(quad c)^[k*(n+1)] 0‖^2 ≤ 144*T*dist x c := by
  obtain ⟨f,a,m,e,j⟩ := Surgery.Circuit.lift h k
  have y := mem_ball_zero_iff.mp (m Charts.center_mem)
  have v := Surgery.Circuit.after a m h.inside e t b
  have z := move a m (disk_square h.inside) e
  rw [norm_pow] at z
  have d := (le_div_iff₀ (pow_pos (sub_pos.mpr y) 2)).mp
    (Univalent.growth h.toCharts.tail_analytic h.toCharts.tail_inj y)
  have u : tailChart c n U ψ (f 0) = quad c ((quad c)^[k*(n+1)] 0) := by
    rw [← j 0 Charts.center_mem,h.toCharts.tail_zero,← iterate_succ_apply' (quad c),
      iterate_succ_apply]
    simp [quad]
  rw [u,quad,h.toCharts.tail_zero,add_sub_cancel_right,norm_pow] at d
  have l : ‖w‖ ≤ T := by
    linarith only [b,
      mul_nonneg (show 0 ≤ T by
        apply nonneg_of_mul_nonneg_left (le_trans (by positivity) b)
        positivity) (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg w)
          (mem_ball_zero_iff.mp h.inside).le (n:=2)))]
  have o : 1-T ≤ 2*(1-‖f 0‖) := by linarith only [v,sq_nonneg (1-‖f 0‖)]
  have D := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sub_nonneg.mpr t.le) o 2) (sq_nonneg ‖(quad c)^[k*(n+1)] 0‖)
  have E := mul_le_mul_of_nonneg_left z (norm_nonneg (deriv (tailChart c n U ψ) 0))
  linarith only [D,d,E,mul_le_mul_of_nonneg_left (avoid h r) (norm_nonneg w),
    mul_le_mul_of_nonneg_right l (dist_nonneg (x:=x) (y:=c))]

/-- This estimate has no restriction on either the number of
completed laps or the depth of the precritical point. -/
public theorem separation (a : Phase c p n) (r : (quad c)^[i] x = 0) (k : ℕ) :
    (1-‖mulAt c p (n+1)‖)^2 * ‖(quad c)^[k*(n+1)] 0‖^2 ≤
      144*‖mulAt c p (n+1)‖*dist x c := by
  have t := near_one ‖mulAt c p (n+1)‖
  have o := tendsto_const_nhds (x:=(1:ℝ)) (f:=𝓝[>] (1:ℝ))
  apply le_of_tendsto_of_tendsto (((o.sub t).pow 2).mul_const (‖(quad c)^[k*(n+1)] 0‖^2))
    ((t.const_mul 144).mul_const (dist x c))
  filter_upwards [self_mem_nhdsWithin,t.eventually (gt_mem_nhds a.multiplier_lt)] with y l e
  obtain ⟨U,V,φ,ψ,w,h,z⟩ := a.almost l e
  exact all_laps h r e z k

public theorem shielded (a : Phase c p n) (l : n+1 ∣ m+1) :
    Gap.Shielded c m (144*‖mulAt c p (n+1)‖/(1-‖mulAt c p (n+1)‖)^2) := by
  intro i _ x r
  obtain ⟨k,d⟩ := l
  have t := separation a r k
  rw [Nat.mul_comm,← d,zero_start] at t
  rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos (sub_pos.mpr a.multiplier_lt) 2),mul_comm]
  exact t

end Laps

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
