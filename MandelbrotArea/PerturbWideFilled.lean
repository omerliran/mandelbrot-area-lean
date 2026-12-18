module

public import MandelbrotArea.PerturbWideFloor
import Ray.Koebe.Koebe
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A universal bound on the radius of the little filled Julia set
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {T : ℂ → ℂ × ℂ → ℂ} {e : ℂ} {p q : ℂ × ℂ × ℂ}

open MeasureTheory
variable {U V : ↑components}

open Renorm.Visits.Punctures
open Shape
variable {H : ↑components} {L : ℝ}

open Renorm Renorm.Contraction.Carve

namespace Wide
variable {U₀ V₀ : Set ℂ} {φ ψ : ℂ → ℂ} (h : Wide x n U₀ V₀ φ ψ)
include h

public lemma central (v : 10^7*‖critical n x‖ ≤ ‖deriv ψ 0‖)
    (l : z ∈ disk) (d : φ z ∈ filled ((quad x)^[n+1]) U₀) : 1/3 ≤ 1-‖z‖^2 := by
  obtain ⟨w,t,b,g⟩ := h.toCharts.extreme h.critical_mem h.restriction.compact
  have k : 2*‖w‖^2 < 1+‖inclusion φ ψ 0‖ := by
    by_contra! q
    have u := h.toCharts.outer_derivative h.inside h.ratio
      (h.toCharts.edge h.inside t b g q)
    linarith only [u,h.floor,mul_le_mul_of_nonneg_right v (norm_nonneg (dyn x n))]
  linarith only [k,pow_le_pow_left₀ (norm_nonneg _) (g _ l d) 2,
    h.toCharts.central h.inside h.ratio]

public theorem filled_bound (v : 10^7*‖critical n x‖ ≤ ‖deriv ψ 0‖)
    (t : z ∈ filled ((quad x)^[n+1]) U₀) : ‖z‖ ≤ 4608*‖critical n x‖ := by
  obtain ⟨w,l,d,m,a,b⟩ := h.toCharts.farthest h.critical_mem h.restriction.compact
  have p := h.pos.trans_le a
  have y : ‖dyn x n‖*‖φ w‖ ≤ 72 := by
    have q := h.toCharts.quadratic_lower l
    have u := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/3) (h.central v l d) 2
    apply le_of_mul_le_mul_right _ p
    linarith only [q,mul_le_mul_of_nonneg_left u
      (show 0 ≤ ‖dyn x n‖ * ‖φ w‖^2 by positivity),
      norm_sub_le ((quad x)^[n+1] (φ w)) (critical n x),a,b]
  have e : ‖z‖ ≤ ‖φ w‖ := m t
  linarith only [e,mul_le_mul_of_nonneg_right h.floor p.le,mul_le_mul_of_nonneg_right y h.pos.le]

public theorem deep (u : 0 < n) (m : 1 ≤ R)
    (v : 10^125*R^2*‖critical n x‖ ≤ ‖deriv ψ 0‖) :
    Perturbation.Deep x n 4608 R := by
  have q : 10^7*‖critical n x‖ ≤ ‖deriv ψ 0‖ := by
    refine le_trans ?_ v
    exact mul_le_mul_of_nonneg_right (by nlinarith only [m]) h.pos.le
  refine ⟨by norm_num,u,by rw [iterate_origin];exact h.pos,?_,?_,?_⟩
  · rintro (_|i) d t
    · omega
    rw [iterate_origin,iterate_origin]
    exact h.earlier m v (by omega)
  · intro j
    rw [iterate_origin,iterate_mul]
    exact h.filled_bound q (show ((quad x)^[n+1])^[j] 0 ∈ filled ((quad x)^[n+1]) U₀ by
      intro k;rw [← iterate_add_apply];exact h.critical_mem _)
  · rw [iterate_origin]
    exact h.strength.trans (by norm_num)

end Wide

end
end MandelbrotArea.Periods.Perturbation
