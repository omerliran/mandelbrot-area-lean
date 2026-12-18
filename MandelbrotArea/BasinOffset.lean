module

public import MandelbrotArea.BasinHeight
public import MandelbrotArea.TailChart
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Ray.Schwarz.SchwarzPick
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Lower bound for the critical displacement

For a nested pullback the inclusion carries w² to w. Schwarz-Pick
bounds how close it can carry zero to the origin. Applying the
quarter theorem in the squared coordinate then gives a lower
bound for the actual critical return.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section


open Renorm
variable {c p z w : ℂ} {n q : ℕ} {g f : ℂ → ℂ} {U V : Set ℂ}

open scoped ComplexConjugate

public lemma pick_offset (a : AnalyticOnNhd ℂ f disk) (m : MapsTo f disk disk)
    (b : w ∈ disk) (e : f (w^2) = w) : ‖w‖ ≤ 3*‖f 0‖ := by
  have d := (a.contDiffOn isOpen_ball.uniqueDiffOn).dist_le_mul_mobius_of_mapsTo_unit_ball
    (m.mono_right ball_subset_closedBall) (mem_ball_zero_iff.mp (disk_square b))
    (show ‖(0:ℂ)‖ < 1 by simp)
  rw [mobius_zero,e,norm_pow] at d
  have r := mem_ball_zero_iff.mp b
  have v : ‖1 - conj w * f 0‖ ≤ 1-‖w‖^2 + ‖w‖*‖w-f 0‖ := by
    have l := norm_add_le (1-conj w*w) (conj w*(w-f 0))
    rw [show 1-conj w*w + conj w*(w-f 0) = 1-conj w*f 0 by ring,
      norm_mul,RCLike.norm_conj,Complex.conj_mul',← Complex.ofReal_one,← Complex.ofReal_pow,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_of_nonneg (by nlinarith [norm_nonneg w])] at l
    exact l
  have t : ‖w-f 0‖*(1-‖w‖^3) ≤ (1-‖w‖^2)*‖w‖^2 := by
    linarith [mul_le_mul_of_nonneg_right v (sq_nonneg ‖w‖)]
  apply (mul_le_mul_iff_left₀ (sub_pos.mpr
    (pow_lt_one₀ (norm_nonneg w) r (by decide : 3 ≠ 0)))).mp
  have l := norm_sub_norm_le w (f 0)
  linarith [mul_le_mul_of_nonneg_right l
    (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg w) r.le (n := 3))),
    mul_nonneg (mul_nonneg (norm_nonneg w) (sq_nonneg (1-‖w‖)))
      (show 0 ≤ 2+‖w‖ by positivity)]

public lemma odd_lower {φ ψ : ℂ → ℂ} (a : Charts c n U V φ ψ) (l : z ∈ disk) :
    ‖z‖*‖deriv φ 0‖ ≤ 2*‖φ z‖ := by
  have d := Univalent.lower a.tail_analytic a.tail_inj
    (mem_ball_zero_iff.mp (disk_square l))
  have m := mul_left_cancel₀ a.nonzero (a.tail_deriv.trans a.derivative)
  rw [a.tail_value l,a.tail_zero,quad,add_sub_cancel_right,m,norm_pow,norm_pow,norm_pow] at d
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith

namespace Pull
variable {φ ψ : ℂ → ℂ} (h : Pull c p n U V φ ψ w)
include h

public theorem return_lower : ‖w‖*‖deriv φ 0‖ ≤ 6*‖critical n c‖ := by
  obtain ⟨f,a,m,l⟩ := factor_chart h.source h.target.analytic
    (h.target.bij.mapsTo.mono_right h.nested)
  have t := h.source.bij.injOn (m (disk_square h.inside)) h.inside
    ((l _ (disk_square h.inside)).trans (h.dst.trans h.src.symm))
  have k := odd_lower h.toCharts (m Charts.center_mem)
  rw [l _ Charts.center_mem,h.toCharts.value] at k
  linarith [mul_le_mul_of_nonneg_right (pick_offset a m h.inside t) (norm_nonneg (deriv φ 0))]

public theorem coordinate_lower : ‖mulAt c p (n+1)‖*(1+‖w‖^2) ≤ 2*‖w‖ := by
  have v := congrArg norm h.tangent
  rw [norm_mul,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num] at v
  have b := norm_pos_iff.mpr (h.source.bij.injOn.deriv_ne_zero isOpen_ball
    h.inside (h.source.analytic _ h.inside))
  apply (mul_le_mul_iff_left₀ b).mp
  linarith [mul_le_mul_of_nonneg_left h.comparison (norm_nonneg w),
    congrArg (fun x ↦ x*(1+‖w‖^2)) v]

end Pull

end
end MandelbrotArea.Periods.ReturnJet
