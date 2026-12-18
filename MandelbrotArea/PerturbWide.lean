module

public import MandelbrotArea.PerturbTower
public import MandelbrotArea.DeepCoverage
public import MandelbrotArea.CriticalJump
public import MandelbrotArea.OrbitCharts
public import MandelbrotArea.CuspMultiplier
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
# Early returns excluded by the conformal radius of a target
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

public structure Wide (x : ℂ) (n : ℕ) (U V : Set ℂ) (φ ψ : ℂ → ℂ) : Prop
    extends Charts x n U V φ ψ where
  restriction : QuadraticLike ((quad x)^[n+1]) U V
  critical_mem : 0 ∈ filled ((quad x)^[n+1]) U
  infinite : InfiniteReturns x
  ratio : 4096*‖critical n x‖ ≤ ‖deriv ψ 0‖

namespace Wide
variable {U₀ V₀ : Set ℂ} {φ ψ : ℂ → ℂ} (h : Wide x n U₀ V₀ φ ψ)
include h

public lemma pos : 0 < ‖critical n x‖ := norm_pos_iff.mpr (h.infinite.no_center n)

public lemma inside : U₀ ⊆ V₀ := subset_closure.trans h.restriction.inside

public lemma strength : ‖critical n x‖ * ‖dyn x n‖ ≤ 33 := by
  have t := h.toCharts.deep_bound h.inside h.ratio h.critical_mem h.restriction.compact
  rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two] at t
  linarith only [t]

public lemma target_upper (p : i < n) :
    ‖deriv ψ 0‖ ≤ 10^122 * ‖dyn x n‖ * ‖critical i x‖^2 := by
  have w : Clearance.Outside x n (1/2) := by
    intro H _ w m z
    apply h.infinite.exceptional_mem.2
    change x ∈ attracting
    rw [← components_cover,← z]
    apply mem_iUnion.mpr
    refine ⟨H,?_⟩
    rw [← Dirichlet.image]
    exact ⟨w,mem_ball_zero_iff.mpr (by linarith),rfl⟩
  obtain ⟨y,⟨j,b,q⟩,r⟩ := Clearance.earlier w (by norm_num) le_rfl p
  have u : y ∉ tailChart x n U₀ ψ '' disk := by
    rintro ⟨v,d,rfl⟩
    exact h.toCharts.track_nonzero b d q
  have v : y ∉ ball (tailChart x n U₀ ψ 0) (‖deriv (tailChart x n U₀ ψ) 0‖/4) :=
    fun g ↦ u (koebe_quarter h.toCharts.tail_analytic h.toCharts.tail_inj g)
  rw [h.toCharts.tail_zero,mem_ball,not_lt] at v
  rw [← h.toCharts.tail_deriv,norm_mul]
  rw [mul_comm _ ‖dyn x n‖,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [r,v,sq_nonneg ‖critical i x‖]) (norm_nonneg _)

public lemma earlier (v : 1 ≤ R) (y : 10^125*R^2*‖critical n x‖ ≤ ‖deriv ψ 0‖)
    (p : i < n) : R * ‖critical n x‖ < ‖critical i x‖ := by
  by_contra! w
  have d := h.pos
  have t := (h.target_upper p).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) w 2) (by positivity))
  have k := mul_le_mul_of_nonneg_right h.strength (by positivity : 0 ≤ R^2*‖critical n x‖)
  linarith only [y,t,k,show 0 < R^2*‖critical n x‖ by positivity]

end Wide

end
end MandelbrotArea.Periods.Perturbation
