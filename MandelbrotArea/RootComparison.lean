module

public import MandelbrotArea.PhysicalGrowth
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
# The critical derivative and the derivative of a nearby landing

On a small fraction of the separating disk, the normalized distance
to a landing controls, and is controlled by, the derivative at the
next critical iterate.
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
namespace RootChart
variable (h : RootChart c x n R)
include h

public lemma comparison (t : 10000000000 * dist c x < R) :
    ‖critical n c‖ ≤ 2 * dist c x * ‖mulAt c x n‖ ∧
    ‖dyn c n‖ ≤ 2 * ‖mulAt c x n‖ ∧
    dist c x * ‖mulAt c x n‖ ≤ 4 * ‖critical n c‖ ∧
    ‖mulAt c x n‖ ≤ 2 * ‖dyn c n‖ := by
  have u := h.injective le_rfl
  have a := (iterate_entire c n).mono (subset_univ (ball x (R/1000000000)))
  have d := dist_nonneg (x:=c) (y:=x)
  have b := physical_growth (z:=c) a u (by linarith)
  rw [(state _ _ _).2.deriv,(state _ _ _).2.deriv,h.land,dist_zero_right,← critical_eq] at b
  have e : ball c (R/1000000000-dist c x) ⊆ ball x (R/1000000000) :=
    ball_subset_ball' (by linarith)
  have w := physical_growth (z:=x) (a.mono e) (u.mono e) (by rw [dist_comm]; linarith)
  rw [(state _ _ _).2.deriv,(state _ _ _).2.deriv] at w
  refine ⟨b.1,b.2,?_,w.2⟩
  by_cases k : c = x
  · rw [k,dist_self,zero_mul]
    positivity
  by_contra! y
  have s : (quad c)^[n] c ∈ ball ((quad c)^[n] x)
      (dist c x * ‖deriv ((quad c)^[n]) x‖ / 4) := by
    rw [mem_ball,h.land,dist_zero_right,← critical_eq,(state _ _ _).2.deriv,lt_div_iff₀ (by norm_num)]
    unfold mulAt at y
    linarith only [y]
  have m : ball x (dist c x) ⊆ ball x (R/1000000000) := ball_subset_ball (by linarith)
  obtain ⟨z,o,f⟩ := koebe_quarter' (a.mono m) (u.mono m) s
  have k' := u (m o) (show c ∈ ball x (R/1000000000) from mem_ball.mpr (by linarith)) f
  rw [k',mem_ball] at o
  exact lt_irrefl _ o

public theorem balance (t : 10000000000 * dist c x < R) :
    ‖dyn c (n+1)‖ ≤ 8 * dist c x * ‖mulAt c x n‖^2 ∧
    dist c x * ‖mulAt c x n‖^2 ≤ 4 * ‖dyn c (n+1)‖ := by
  obtain ⟨a,b,d,e⟩ := h.comparison t
  rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two]
  constructor
  · linarith only [mul_le_mul a b (norm_nonneg _) (by positivity)]
  linarith only [mul_le_mul d e (norm_nonneg _) (by positivity)]

end RootChart

end
end MandelbrotArea.Periods.Renorm.Visits
