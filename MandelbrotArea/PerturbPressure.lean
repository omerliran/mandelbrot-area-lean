module

public import MandelbrotArea.PerturbFold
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
# A slope dichotomy for a return with a large inverse disk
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

open Renorm.Visits

public structure Reverse (f g : ℂ → ℂ) (x : ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  origin : AnalyticAt ℂ f 0
  ana : AnalyticOnNhd ℂ g (ball x r)
  zero : g x = 0
  eq : ∀ w ∈ ball x r, f (g w) = w

namespace Reverse
variable (h : Reverse f g x r)
include h

public lemma inj : InjOn g (ball x r) := fun _ a _ b t ↦
  (h.eq _ a).symm.trans ((congrArg f t).trans (h.eq _ b))

public lemma product : ‖deriv f 0‖ * ‖deriv g x‖ = 1 := by
  have d := h.origin.differentiableAt.hasDerivAt.comp_of_eq x
    (h.ana x (mem_ball_self h.pos)).differentiableAt.hasDerivAt h.zero.symm
  have v : id =ᶠ[𝓝 x] f ∘ g := by
    filter_upwards [ball_mem_nhds x h.pos] with w t using (h.eq w t).symm
  have m := congrArg norm ((d.congr_of_eventuallyEq v).unique (hasDerivAt_id x))
  rwa [norm_mul,norm_one] at m

public lemma positive : 0 < ‖deriv f 0‖ :=
  pos_of_mul_pos_left (show 0 < ‖deriv f 0‖*‖deriv g x‖ by rw [h.product];norm_num) (norm_nonneg _)

public lemma origin_eq : f 0 = x := by
  rw [← h.zero,h.eq _ (mem_ball_self h.pos)]

public lemma image (v : 4*‖z‖*‖deriv f 0‖ < r) : z ∈ g '' ball x r := by
  apply koebe_quarter' h.ana h.inj
  rw [mem_ball,h.zero,dist_zero_right]
  have p := mul_lt_mul_of_pos_right v (show 0 < ‖deriv g x‖ from
    pos_of_mul_pos_right (by rw [h.product];norm_num) (norm_nonneg _))
  rw [mul_assoc (4*‖z‖),h.product,mul_one] at p
  linarith

public lemma right (v : 4*‖z‖*‖deriv f 0‖ < r) : g (f z) = z := by
  obtain ⟨w,t,rfl⟩ := h.image v
  rw [h.eq w t]

public lemma growth (v : 8*dist z x < r) : ‖g z‖ * ‖deriv f 0‖ ≤ 2*dist z x := by
  have p := mul_le_mul_of_nonneg_right (physical_growth h.ana h.inj v).1 (norm_nonneg (deriv f 0))
  rw [h.zero,dist_zero_right,mul_assoc (2*dist z x),mul_comm ‖deriv g x‖,h.product,mul_one] at p
  exact p

public lemma pressure (d : 0 < ‖x‖) (v : 4*‖x‖*‖deriv f 0‖*‖x‖ < r)
    (w : 8*dist (f (x^2)) x < r) (u : dist (f (x^2)) x ≤ K*‖x‖) :
    ‖x‖ * ‖deriv f 0‖ ≤ 2*K := by
  have p := h.growth w
  rw [h.right (by rw [norm_pow]; linarith only [v]),norm_pow] at p
  apply le_of_mul_le_mul_right _ d
  linarith only [p,u]

end Reverse

end
end MandelbrotArea.Periods.Perturbation
