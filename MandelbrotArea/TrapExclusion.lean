module

public import MandelbrotArea.TrapChart
public import MandelbrotArea.OmittedGrowth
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
# Excluding a short trapping return by a parameter gap

A short trapping return puts the displaced parameter in the half
multiplier disk. The center of that component would violate the gap.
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

public theorem earlier_chart (v : NoShort c n) (s : Schottky.clear c R n)
    (m : period H ≤ n) (a : ‖z‖ ≤ 1/2) :
    R ≤ 9 * dist c (Dirichlet.g H z) := by
  have u : Univalent.Sheet (Dirichlet.g H) :=
    ⟨(inverseBranch (central H)).analytic,(inverseBranch (central H)).injective⟩
  have t : c ∉ Dirichlet.g H '' ball 0 1 := by
    rw [Dirichlet.image]
    exact fun w ↦ v _ m (period_spec H w).1
  have y := u.opposite t (show ‖z‖ < 1 by linarith)
  rw [show Dirichlet.g H 0 = (central H).val from (inverseBranch (central H)).center,
    dist_comm (Dirichlet.g H z) c] at y
  have d : R ≤ dist (central H).val c := by
    by_contra! l
    exact s _ (mem_ball.mpr l) _ (by have := period_pos H; omega) (central_hit H).hit
  have k := Univalent.stretch_mono (norm_nonneg _) a (by norm_num)
  rw [show Univalent.stretch (1/2) = 9 by norm_num [Univalent.stretch]] at k
  exact (d.trans y).trans (mul_le_mul_of_nonneg_right k dist_nonneg)

public theorem TwinDisk.limited (u : TwinDisk z x w r j) (d : w ≠ 0) (a : w^2+z = x)
    (b : (quad z)^[j] x = 0) (v : NoShort c n) (s : Schottky.clear c R n)
    (l : j < n) (h : 9 * dist c z < R) :
    r ≤ 100000000000000 * dist z x := by
  rw [dist_comm,dist_eq_norm,← a,add_sub_cancel_right,norm_pow]
  by_contra! y
  obtain ⟨H,m,t,e,q⟩ := u.chart d a y b
  have f := earlier_chart v s (m.trans l) e
  rw [q] at f
  exact h.not_ge f

end
end MandelbrotArea.Periods.Renorm.Visits
