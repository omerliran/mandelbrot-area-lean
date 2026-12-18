module

public import MandelbrotArea.RimReturnProtectedSpacing
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Uniform gap of the terminal real mark from all earlier preimages
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real
namespace MandelbrotArea.Rigidity.Segment
noncomputable section

open Renorm Renorm.RealBounds GapVelocity
namespace Inverse
variable {a c t k K : ℝ} {q n i j : ℕ} {z : ℂ}

variable {R : ℝ} {g : ℂ → ℂ}

namespace Protected
variable (h : Protected t q z R g)
include h

public lemma weight_pos (p : 0 < q) : 0 < |D q (q-1) t| :=
  abs_pos.mpr (D_ne h.shadow (by omega))

public theorem avoid {y : ℂ} (p : 0 < q) (l : i ≤ q-1) (u : (quad (t:ℂ))^[i] y = 0)
    (v : y ≠ z) :
    1 ≤ 16*D q (q-1) t^2 * dist z y ∧
      1 ≤ 3296*D q (q-1) t^2 * dist (t:ℂ) y := by
  have b := h.spacing p i l y u v
  rw [← dist_eq_norm,dist_comm] at b
  have d := h.weight_pos p
  have k := (div_le_iff₀' (show 0 < 16*D q (q-1) t^2 by
    rw [← sq_abs];positivity)).mp b
  refine ⟨k,?_⟩
  linarith only [k,mul_le_mul_of_nonneg_left (h.compare l u v).2 (sq_nonneg (D q (q-1) t))]

public lemma solution (l : i < q) : (quad (t:ℂ))^[i] (mark q i t) = 0 := by
  rw [identify h.shadow l,h.shadow.coe (by omega) (by omega),← iterate_add_apply,
    show i+(q-i-1)=q-1 by omega]
  exact h.shadow.ends

public theorem mark_gap (w : Row c q) (b : t ∈ Icc c w.record.root) (l : i < q-1) :
    1 ≤ 16*D q (q-1) t^2 * (mark q i t-mark q (q-1) t) := by
  have a := least_mark w l b
  have e : ((mark q (q-1) t:ℝ):ℂ) = z := by
    rw [start h.shadow w.pos]
    exact h.shadow.coe one_pos w.pos
  have v : (mark q i t:ℂ) ≠ z := by
    rw [← e]
    exact fun u ↦ a.ne' (Complex.ofReal_injective u)
  have y := (h.avoid w.pos l.le (h.solution (by omega : i < q)) v).1
  rw [← e,dist_comm,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (sub_pos.mpr a)] at y
  exact y

public theorem mark_clear (w : Row c q) (b : t ∈ Icc c w.record.root) (l : i < q-1) :
    1 ≤ 4*|D q (q-1) t| * |mark q (i+1) t| := by
  have d := h.mark_gap w b l
  have e : t ≤ mark q (q-1) t := by
    rcases b.2.eq_or_lt with u|u
    · rw [u,start (at_center w.record.hit) w.pos,Complex.ofReal_re]
    exact (above_parameter w ⟨b.1,u⟩).le
  rw [mark_step h.shadow l] at d
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_abs,sq_abs]
  linarith only [d,mul_le_mul_of_nonneg_left e (sq_nonneg (D q (q-1) t))]

end Protected

end Inverse

end
end MandelbrotArea.Rigidity.Segment
