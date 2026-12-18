module

public import MandelbrotArea.PerturbTrace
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
# Holomorphic displacement in units of conformal radius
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

namespace Atlas
variable (A : Atlas T)

@[expose] public def size (U : ↑components) (e : ℂ) := deriv ((A.label U).g e) 0

public lemma size_analytic (U : ↑components) : AnalyticOnNhd ℂ (A.size U) (ball 0 1) := by
  unfold size
  simpa [iteratedDeriv_one] using coefficients (A.label U).analytic 1

public lemma size_ne (U : ↑components) (l : ‖e‖ < 1) : A.size U e ≠ 0 :=
  ((A.label U).inj l).deriv_ne_zero isOpen_ball origin ((A.label U).slice l 0 origin)

@[expose] public def displacement (x : ℂ) (U : ↑components) (e : ℂ) :=
  (A.trace x e - (A.label U).g e 0) / A.size U e

public lemma displacement_analytic (h : x ∈ closure attracting) (U : ↑components) :
    AnalyticOnNhd ℂ (A.displacement x U) (ball 0 1) := by
  have q := A.loc_analytic (U,⟨0,origin⟩)
  exact fun z v ↦ (((A.trace_spec h).1 z v).sub (q z v)).div
    (A.size_analytic U z v) (A.size_ne U (mem_ball_zero_iff.mp v))

public lemma displacement_floor (h : x ∈ closure attracting) (u : x ∉ attracting)
    (U : ↑components) (l : ‖e‖ < 1) : 1 ≤ 4 * ‖A.displacement x U e‖ := by
  have y : A.trace x e ∉ A.part e U := fun t ↦ A.trace_out l h u (mem_iUnion.mpr ⟨U,t⟩)
  have r : ‖A.size U e‖/4 ≤ dist (A.trace x e) ((A.label U).g e 0) :=
    le_of_not_gt fun t ↦ y (koebe_quarter ((A.label U).slice l) ((A.label U).inj l)
      (mem_ball.mpr t))
  rw [displacement,norm_div,← mul_div_assoc,le_div_iff₀ (norm_pos_iff.mpr (A.size_ne U l))]
  rw [dist_eq_norm] at r
  linarith only [r]

public theorem displacement_estimate (h : x ∈ closure attracting) (u : x ∉ attracting)
    (U : ↑components) (l : ‖e‖ < 1) :
    (1-‖e‖)*Real.log (8*‖A.displacement x U e‖) ≤
      (1+‖e‖)*Real.log (8*‖A.displacement x U 0‖) ∧
    (1-‖e‖)*Real.log (8*‖A.displacement x U 0‖) ≤
      (1+‖e‖)*Real.log (8*‖A.displacement x U e‖) :=
  log_estimate (A.displacement_analytic h U) (by norm_num)
    (fun z v ↦ by linarith only [A.displacement_floor h u U (mem_ball_zero_iff.mp v)]) l

public lemma deriv_id (U : ↑components) :
    jac U * ‖deriv (Dirichlet.g U) 0‖ = 1 := by
  have a := congrArg norm (inverseBranch (central U)).derivative
  rw [norm_mul,norm_one] at a
  have k : jac U = ‖centerDerivative (central U).val (Periods.index (central U))‖ := by
    rw [Periods.index,central_spec];rfl
  rw [k]
  exact a

public lemma at_start (h : x ∈ closure attracting) (U : ↑components) :
    ‖A.displacement x U 0‖ = dist x (central U).val * jac U := by
  have q : (A.label U).g 0 =ᶠ[𝓝 0] Dirichlet.g U :=
    (isOpen_ball.eventually_mem origin).mono (fun _ l ↦ A.start U (mem_ball_zero_iff.mp l))
  have b : Dirichlet.g U 0 = (central U).val := (inverseBranch (central U)).center
  rw [displacement,(A.trace_spec h).2.1,size,q.deriv_eq,q.eq_of_nhds,b,norm_div,← dist_eq_norm,
    div_eq_iff (norm_pos_iff.mpr (q.deriv_eq ▸ A.size_ne U (by norm_num : ‖(0:ℂ)‖ < 1))).ne',
    mul_assoc,deriv_id,mul_one]

end Atlas

end
end MandelbrotArea.Periods.Perturbation
