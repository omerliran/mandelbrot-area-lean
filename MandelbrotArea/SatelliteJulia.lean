module

public import MandelbrotArea.ExteriorPick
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
# Julia's boundary inequality at the satellite root

Take a radial limit of the two-point estimate, retaining the
exact angular derivative. This bounds the change of the short
multiplier everywhere in a horodisk of the child.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

open scoped ComplexConjugate
namespace Repels
variable {k : ℕ} {b w : ℂ} {R : ℂ → ℂ} (h : Repels R b k)
include h

public lemma speed : ‖deriv R 1‖ * (k:ℝ)^2 = 1 := by
  have t := congrArg norm h.slope
  rwa [norm_mul,norm_pow,Complex.norm_natCast,norm_neg,h.unit] at t

public lemma radial {r : ℝ} (_x : 0 < r) (y : r < 1) :
    ‖R r‖^2 - 1 ≤ (1-r) * ((‖R r‖+1)*‖dslope R 1 r‖) := by
  have n := norm_sub_norm_le (R r) (R 1)
  have e := congrArg norm (sub_smul_dslope R 1 r)
  rw [smul_eq_mul,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_neg (sub_neg.mpr y),neg_sub,Complex.ofReal_one] at e
  rw [h.attachment,h.unit] at n
  rw [h.attachment] at e
  rw [← e] at n
  nlinarith [mul_le_mul_of_nonneg_right n (by positivity : 0 ≤ ‖R r‖+1)]

public lemma approach (s : w ∈ ball (0:ℂ) 1) :
    ∀ᶠ (r : ℝ) in 𝓝[<] (1:ℝ), (1-‖w‖^2)*(1+r)*‖conj (R w)*R r-1‖^2 ≤
      (‖R w‖^2-1)*((‖R r‖+1)*‖dslope R 1 r‖)*‖conj w*r-1‖^2 := by
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds
    (lt_mem_nhds (show (0:ℝ)<1 by norm_num))] with r hr h0
  have y : r < 1 := hr
  have x : 0 < r := h0
  have u : ‖(r:ℂ)‖ = r := by rw [Complex.norm_real,Real.norm_of_nonneg x.le]
  have t := Pick.pair h.analytic h.outside s (mem_ball_zero_iff.mpr (u.trans_lt y))
  rw [u] at t
  have v := (show 0 ≤ ‖R w‖^2 - 1 by nlinarith [h.outside w s])
  have k := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.radial x y) v)
    (sq_nonneg ‖conj w*r-1‖)
  exact le_of_mul_le_mul_left (a:=1-r) (by linarith only [t.trans k]) (sub_pos.mpr y)

public theorem julia (s : w ∈ ball (0:ℂ) 1) :
    (1-‖w‖^2)*(k:ℝ)^2*‖R w-b‖^2 ≤ (‖R w‖^2-1)*‖w-1‖^2 := by
  have l : Tendsto Complex.ofReal (𝓝[<] 1) (𝓝 1) := by
    rw [← Complex.ofReal_one]
    exact Complex.continuous_ofReal.continuousAt.continuousWithinAt
  have t := h.regular.continuousAt.tendsto.comp l
  have d := (h.regular.dslope (c:=1)).continuousAt.tendsto.comp l
  have left := ((tendsto_const_nhds (x:=(1-‖w‖^2))).mul
    ((tendsto_const_nhds (x:=(1:ℝ))).add (show Tendsto id (𝓝[<] (1:ℝ)) (𝓝 1) from
      tendsto_id.mono_left nhdsWithin_le_nhds))).mul
    (((tendsto_const_nhds (x:=conj (R w))).mul t |>.sub (tendsto_const_nhds (x:=(1:ℂ)))).norm.pow 2)
  have right := ((tendsto_const_nhds (x:=‖R w‖^2-1)).mul
    ((t.norm.add (tendsto_const_nhds (x:=(1:ℝ)))).mul d.norm)).mul
    (((tendsto_const_nhds (x:=conj w)).mul l |>.sub (tendsto_const_nhds (x:=(1:ℂ)))).norm.pow 2)
  have v := le_of_tendsto_of_tendsto left right (h.approach s)
  have a := Pick.defect (R w) b
  rw [h.unit,one_pow,sub_self,mul_zero,← norm_neg (b-R w),neg_sub] at a
  have g : ‖conj w-1‖ = ‖w-1‖ := by rw [← Complex.norm_conj (w-1),map_sub,map_one]
  rw [h.attachment,h.unit,dslope_same,mul_one,g,sub_eq_zero.mp a] at v
  have e := mul_le_mul_of_nonneg_right v (sq_nonneg (k:ℝ))
  linarith only [e,congrArg (fun x ↦ (‖R w‖^2-1)*x*‖w-1‖^2) h.speed]

end Repels

end NeutralCycle

end
end MandelbrotArea.Periods
