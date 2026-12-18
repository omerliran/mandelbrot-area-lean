module

public import MandelbrotArea.MidpointRatio
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The only return without a companion

A unique return below the search threshold must be at half the
period. Both halves follow the same inverse branch near zero.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

public lemma FirstHit.mid_bound (h : FirstHit c n) (l : j < n) (q : 2*(j+1) = n+1)
    (u : ∀ i < n, i ≠ j → 256*‖critical j c‖^2*‖dyn c n‖ < ‖critical i c‖) :
    ‖critical j c‖ * ‖dyn c n‖ ≤ 9/4 := by
  let R := 256*‖critical j c‖^2*‖dyn c n‖
  have d := norm_pos_iff.mpr h.regular
  have b := norm_pos_iff.mpr (h.earlier _ l)
  have t := (div_le_iff₀ (by positivity : 0 < 4*‖dyn c n‖)).mp (h.clear _ l)
  have a : 4 * ‖critical j c‖^2 * ‖dyn c n‖ < R := by
    unfold R
    linarith only [mul_pos (sq_pos_of_pos b) d]
  obtain ⟨i,k,g,s,⟨v,e,f⟩,⟨z,o,y⟩⟩ := h.encounter l a
  have m : i = j := by
    by_contra w
    have x := s.solves _ o
    rw [y,← critical_eq,zero_add] at x
    have d' := u i k w
    change R < ‖critical i c‖ at d'
    rw [x,norm_mul,Complex.norm_real,Real.norm_of_nonneg s.pos.le] at d'
    exact d'.not_ge (mul_le_of_le_one_right s.pos.le (mem_ball_zero_iff.mp o).le)
  subst i
  have w := s.solves _ e
  rw [f,stage,Nat.sub_add_cancel l.le,h.hit,zero_add] at w
  have r := (mul_eq_zero.mp w.symm).resolve_left (Complex.ofReal_ne_zero.mpr s.pos.ne')
  subst v
  rw [show n-j = j+1 by omega] at f
  obtain ⟨x,x'⟩ := double_growth s o y f b (by
    unfold R
    linarith only [mul_le_mul_of_nonneg_right t b.le])
  have r := NeutralCycle.weight_add c c j (j+1)
  change dyn c (j+(j+1)) = mulAt c ((quad c)^[j+1] c) j * dyn c (j+1) at r
  rw [show j+(j+1)=n by omega,← critical_eq,dyn_succ] at r
  rw [r,norm_mul,norm_mul,norm_mul,Complex.norm_two]
  linarith only [mul_le_mul x x' (by positivity) (by norm_num)]

end
end MandelbrotArea.Periods.Renorm.Visits
