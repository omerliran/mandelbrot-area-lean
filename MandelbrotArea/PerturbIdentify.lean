module

public import MandelbrotArea.PerturbBound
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
# Matching multiplier coordinates with those of actual components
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

public lemma Atlas.start (A : Atlas T) (U : ↑components) (b : ‖w‖ < 1) :
    (A.label U).g 0 w = Dirichlet.g U w := by
  have z : ‖(0:ℂ)‖ < 1 := by norm_num
  have h := A.initial.mark ((A.label U).inside z b)
  have v : (A.label U).g 0 w ∈ U.val := by
    rw [← A.source U]
    exact ⟨w,mem_ball_zero_iff.mpr b,rfl⟩
  exact NeutralCycle.inner_value U rfl v h.1.1
    ((A.initial.mult_eq _ _ _).symm.trans ((A.label U).weight z b))
    (mem_ball_zero_iff.mpr b)

public structure Model (H : ↑components) (T : ℂ → ℂ × ℂ → ℂ) (e : ℂ)
    extends Atlas T where
  radius : ‖e‖ < 1
  finish : T e = kernel H
  control : ∃ δ, Step H 128 δ
  inner : Step H 4 (1/4)

namespace Model
variable (A : Model H T e)

include A in
public lemma small : Small (kernel H) := A.finish ▸ A.deformation.small _ A.radius.le

include A in
public lemma locus_eq (k : ℕ) : locus (T e) k = slice H k := by
  rw [A.finish]
  exact exact_slice A.control.choose_spec A.small k

public lemma mark (U : ↑components) (b : ‖w‖ < 1) :
    ∃ y, ExactMark (lift H ((A.label U).g e w)) y (period H * period U) ∧
      mulAt (lift H ((A.label U).g e w)) y (period H * period U) = w := by
  have v := (A.label U).inside A.radius b
  have m := (A.label U).weight A.radius b
  rw [A.finish] at v m
  have p := A.control.choose_spec
  have d := regular_scale p v.capture.1.interior.le
  let x := lift H ((A.label U).g e w)
  let y := (A.label U).mark e w / Shape.scale H x
  have s : Shape.phase H x y = (A.label U).mark e w := mul_div_cancel₀ _ d
  rw [← s] at v m
  exact ⟨y,forward_fixed p v,(cycle_weight d _ _).symm.trans m⟩

public lemma identify (t : period V = period H * period U) (b : ‖w‖ < 1)
    (j : lift H ((A.label U).g e w) ∈ V.val) :
    EqOn ((A.label U).g e) (project H ∘ Dirichlet.g V) (ball 0 1) := by
  have h : AnalyticOnNhd ℂ (lift H ∘ (A.label U).g e) (ball 0 1) :=
    fun w hw ↦ (lift_analytic H _).comp ((A.label U).slice A.radius w hw)
  have y : AnalyticOnNhd ℂ (Dirichlet.g V) (ball 0 1) := (inverseBranch (central V)).analytic
  have u := mem_ball_zero_iff.mpr b
  have g : EqOn (lift H ∘ (A.label U).g e) (Dirichlet.g V) (ball 0 1) := by
    apply h.eqOn_of_preconnected_of_eventuallyEq y (convex_ball _ _).isPreconnected u
    filter_upwards [isOpen_ball.eventually_mem u,
      (h w u).continuousAt.eventually ((component_open V.property).eventually_mem j)] with z hz m
    obtain ⟨a,b,c⟩ := A.mark U (mem_ball_zero_iff.mp hz)
    exact NeutralCycle.inner_value V t m b.1 c hz
  intro z hz
  rw [comp_apply,← g hz,comp_apply,project_lift]

public lemma region_eq (z : EqOn ((A.label U).g e) (project H ∘ Dirichlet.g V) (ball 0 1)) :
    A.part e U = project H '' V.val := by
  rw [Atlas.part,Sheet.region,image_congr z,image_comp,Dirichlet.image]

end Model

end
end MandelbrotArea.Periods.Perturbation
