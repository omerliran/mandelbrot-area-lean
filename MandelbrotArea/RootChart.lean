module

public import MandelbrotArea.ReturnGapCoverage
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
# A common univalence disk for all iterates landing at zero

The input is separation from the other preimages of zero, including
those of the same depth. Each earlier phase then omits its opposite
and zero on the entire separating disk.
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

open Rigidity

public structure RootChart (c x : ℂ) (n : ℕ) (R : ℝ) : Prop where
  pos : 0 < R
  land : (quad c)^[n] x = 0
  regular : mulAt c x n ≠ 0
  space : Spacing c n x R

namespace RootChart
variable (h : RootChart c x n R)
include h

public lemma before (l : i < n) : (quad c)^[i] x ≠ 0 :=
  fun e ↦ h.regular (precritical_zero l e)

public lemma unique (l : i ≤ n) (t : z ∈ ball x R) (e : (quad c)^[i] z = 0) : z = x :=
  Classical.byContradiction fun v ↦ (h.space i l z e v).not_gt (by
    rw [← dist_eq_norm]; exact mem_ball.mp t)

public lemma opposite (l : i < n) (t : z ∈ ball x R) :
    (quad c)^[i] z ≠ -(quad c)^[i] x := by
  intro e
  have y : (quad c)^[i+1] z = (quad c)^[i+1] x := by
    rw [iterate_succ_apply',iterate_succ_apply',e,quad,quad,neg_sq]
  have d : (quad c)^[n] z = 0 := by
    rw [← Nat.sub_add_cancel l,iterate_add_apply,y,← iterate_add_apply,
      Nat.sub_add_cancel l,h.land]
  rw [h.unique le_rfl t d] at e
  apply h.before l
  linear_combination e/2

public lemma phase_bound (l : i < n) (t : z ∈ ball x (safe R)) :
    ‖(quad c)^[i] z‖ ≤ 3*‖(quad c)^[i] x‖ := by
  let F := fun y ↦ (quad c)^[i] y / (-(quad c)^[i] x)
  have d := neg_ne_zero.mpr (h.before l)
  have a : AnalyticOnNhd ℂ F (ball x R) := fun w _ ↦
    (iterate_entire c i w (mem_univ _)).div_const
  have u (w) (s : w ∈ ball x R) : F w ≠ 0 := by
    apply div_ne_zero _ d
    intro b
    exact h.before l (by rw [← h.unique l.le s b]; exact b)
  have v (w) (s : w ∈ ball x R) : F w ≠ 1 :=
    fun y ↦ h.opposite l s ((div_eq_one_iff_eq d).mp y)
  have y := omitted_bound a h.pos u v le_rfl (by
    rw [show F x = _ from rfl,norm_div,norm_neg,div_self (norm_ne_zero_iff.mpr (h.before l))]) t
  rwa [show F z = _ from rfl,norm_div,div_le_iff₀ (norm_pos_iff.mpr d),norm_neg,
    one_pow,mul_one] at y

end RootChart

end
end MandelbrotArea.Periods.Renorm.Visits
