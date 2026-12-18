module

public import MandelbrotArea.OrbitEnclosure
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
# A bound on the second return at a center

With one exception there must be a second visit whose size is bounded
by the first size squared times the terminal dynamical derivative.
The exception requires an even period and a visit at its midpoint.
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

public theorem FirstHit.second (h : FirstHit c n) (s : NoShort c n) (l : j < n)
    (q : 2*(j+1) ≠ n+1) :
    ∃ i < n, i ≠ j ∧ ‖critical i c‖ ≤ 256 * ‖critical j c‖^2 * ‖dyn c n‖ := by
  let R := 256 * ‖critical j c‖^2 * ‖dyn c n‖
  have d := norm_pos_iff.mpr h.regular
  have b := norm_pos_iff.mpr (h.earlier _ l)
  have t := (div_le_iff₀ (by positivity : 0 < 4*‖dyn c n‖)).mp (h.clear _ l)
  have a : 4 * ‖critical j c‖^2 * ‖dyn c n‖ < R := by
    unfold R
    linarith only [mul_pos (sq_pos_of_pos b) d]
  have y : 64 * ‖critical j c‖ ≤ R := by
    unfold R
    linarith only [mul_le_mul_of_nonneg_right t b.le]
  obtain ⟨i,m,p,w⟩ := h.complement s l a
  by_cases e : i = j
  · subst i
    refine ⟨n-j-1,by omega,by omega,?_⟩
    change ‖critical (n-j-1) c‖ ≤ R
    have u := w y
    exact le_of_sq_le_sq (by linarith [sq_nonneg ‖critical (n-j-1) c‖])
      ((norm_nonneg _).trans p.le)
  exact ⟨i,m,e,p.le⟩

public theorem center_second (H : ↑components) (l : j < period H-1)
    (q : 2*(j+1) ≠ period H) :
    ∃ i < period H-1, i ≠ j ∧ ‖critical i (central H)‖ ≤
      256 * ‖critical j (central H)‖^2 * ‖dyn (central H) (period H-1)‖ :=
  (central_hit H).second (before H (Dirichlet.center_in H)) l (by
    rwa [Nat.sub_add_cancel (period_pos H)])

end
end MandelbrotArea.Periods.Renorm.Visits
