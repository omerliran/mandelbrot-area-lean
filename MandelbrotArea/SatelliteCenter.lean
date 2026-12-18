module

public import MandelbrotArea.SatelliteJulia
import Ray.Koebe.DiskArea
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Uniqueness
import Ray.Multibrot.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Analytic.IsolatedZeros
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Complex.Schwarz

/-!
# A quadratic bound for the short multiplier at a child center

The same argument gives a disk about the attachment in multiplier
coordinates that contains the image of an entire horodisk.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

namespace Repels
variable {k : ℕ} {b w : ℂ} {R : ℂ → ℂ} (h : Repels R b k)
include h

public lemma reduced (s : w ∈ ball (0:ℂ) 1) :
    (1-‖w‖^2)*(k:ℝ)^2*‖R w-b‖ ≤ (‖R w-b‖+2)*‖w-1‖^2 := by
  have e := norm_sub_norm_le (R w) b
  rw [h.unit] at e
  have p : 0 < ‖R w-b‖ := by linarith [h.outside _ s]
  have t : ‖R w‖^2-1 ≤ (‖R w-b‖+2)*‖R w-b‖ := by nlinarith [norm_nonneg (R w)]
  apply le_of_mul_le_mul_right _ p
  linarith only [(h.julia s).trans (mul_le_mul_of_nonneg_right t (sq_nonneg ‖w-1‖))]

public theorem center : ‖R 0-b‖ ≤ 2/((k:ℝ)^2-1) := by
  have t := h.reduced (mem_ball_self one_pos)
  rw [norm_zero,zero_sub,norm_neg,norm_one] at t
  have k1 : (1:ℝ) < k := by exact_mod_cast h.many
  exact (le_div_iff₀ (by nlinarith)).mpr (by linarith)

public lemma horodisk {r : ℝ} (p : 0 < r) (s : w ∈ ball (0:ℂ) 1)
    (t : (2+r)*‖w-1‖^2 < r*((1-‖w‖^2)*(k:ℝ)^2)) :
    R w ∈ ball b r := by
  have j := h.reduced s
  apply mem_ball_iff_norm.mpr
  by_contra! n
  have v : 0 < (1-‖w‖^2)*(k:ℝ)^2 - ‖w-1‖^2 := by
    apply pos_of_mul_pos_left _ p.le
    linarith [sq_nonneg ‖w-1‖]
  linarith [mul_le_mul_of_nonneg_right n v.le]

public lemma disk {r u : ℝ} (p : 0 < r) (s : ‖w‖ ≤ u) (l : u < 1)
    (t : (2+r)*(1+u) < r*(1-u)*(k:ℝ)^2) : R w ∈ ball b r := by
  apply h.horodisk p (mem_ball_zero_iff.mpr (s.trans_lt l))
  have v : ‖w-1‖ ≤ 1+u := by linarith [norm_sub_le w (1:ℂ),norm_one (α:=ℂ)]
  have u0 := (norm_nonneg w).trans s
  have x := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) v 2)
    (show 0 ≤ 2+r by positivity)
  have j := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) s 2)
    (show 0 ≤ r*(k:ℝ)^2 by positivity)
  linarith [mul_lt_mul_of_pos_right t (show 0 < 1+u by linarith)]

end Repels

public theorem Drop.center_bound {a : ↑centers} {c p : ℂ} {m k : ℕ} (h : Drop a c p m k) :
    ∃ y : ℂ, point a y m = y ∧ 1 < ‖mulAt a y m‖ ∧
      ‖mulAt a y m - mulAt c p m‖ ≤ 2 / ((k:ℝ)^2 - 1) := by
  obtain ⟨f,x⟩ := h.local_short
  obtain ⟨_,R,_,r,_,j⟩ := h.repelling (f:=f) ⟨x.1,x.2.1,x.2.2⟩
  obtain ⟨y,e,b⟩ := j 0 (mem_ball_self zero_lt_one)
  rw [(inverseBranch a).center] at e b
  exact ⟨y,e,b.symm ▸ r.outside 0 (mem_ball_self zero_lt_one),by rw [b]; exact r.center⟩

end NeutralCycle

end
end MandelbrotArea.Periods
