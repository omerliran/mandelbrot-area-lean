module

public import MandelbrotArea.PerturbRadius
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
# The physical parameter at the end of the holomorphic motion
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

namespace Model
variable (A : Model H T e)

public lemma target_eq : A.target e = attractors H := by
  rw [← union_slices A.inner]
  ext z
  constructor
  · intro t
    obtain ⟨U,p⟩ := mem_iUnion.mp t
    refine mem_iUnion.mpr ⟨period U,?_⟩
    rw [← A.locus_eq,A.partition A.radius]
    exact mem_iUnion.mpr ⟨⟨U,rfl⟩,p⟩
  intro t
  obtain ⟨k,p⟩ := mem_iUnion.mp t
  rw [← A.locus_eq,A.partition A.radius] at p
  obtain ⟨U,j⟩ := mem_iUnion.mp p
  exact mem_iUnion.mpr ⟨U.val,j⟩

@[expose] public def transform (x : ℂ) := lift H (A.trace x e)

public lemma transforms (h : x ∈ closure attracting) :
    A.transform x ∈ boundedReturns H := by
  have m : A.trace x e ∈ closure (attractors H) := by
    rw [← A.target_eq,← A.toAtlas.target_eq A.radius]
    exact ⟨_,(A.trace_spec h).2.2 e A.radius,rfl⟩
  exact (show A.trace x e ∈ domain H from
    closure_minimal (show attractors H ⊆ domain H from inter_subset_left) (domain_closed H) m)

public theorem image_exceptional (h : x ∈ closure attracting) (u : x ∉ attracting) :
    A.transform x ∈ exceptional := by
  have b := A.transforms h
  refine ⟨boundedReturns_to_M A.inner b,fun t ↦ A.trace_out A.radius h u ?_⟩
  rw [A.target_eq];exact ⟨b,t⟩

public lemma send_g (U : ↑components) (l : ‖w‖ < 1) :
    A.transform (Dirichlet.g U w) = Dirichlet.g (A.copy U) w := by
  let i : Atlas.Label := (U,⟨w,mem_ball_zero_iff.mpr l⟩)
  have m : A.trace ((A.label U).g 0 w) e = (A.label U).g e w :=
    A.trace_label A.radius i
  rw [transform,← A.start U l,m,A.chart U (mem_ball_zero_iff.mpr l),comp_apply,lift_project]

public lemma send_center (U : ↑components) :
    A.transform (central U) = (central (A.copy U)).val :=
  (congrArg A.transform (inverseBranch (central U)).center.symm).trans
    ((A.send_g U (by norm_num : ‖(0:ℂ)‖ < 1)).trans (inverseBranch (central (A.copy U))).center)

public lemma size_end (U : ↑components) :
    jac (A.copy U) * ‖A.size U e‖ = jac H / 2 := by
  have h : (A.label U).g e =ᶠ[𝓝 0] project H ∘ Dirichlet.g (A.copy U) :=
    (isOpen_ball.eventually_mem origin).mono (fun _ v ↦ A.chart U v)
  have b : DifferentiableAt ℂ (Dirichlet.g (A.copy U)) 0 :=
    ((inverseBranch (central (A.copy U))).analytic _ origin).differentiableAt
  rw [Atlas.size,h.deriv_eq,deriv_comp 0 (project_deriv H _).differentiableAt b,
    (project_deriv H _).deriv,norm_mul,norm_div,Complex.norm_two,modulus,
    mul_left_comm,Atlas.deriv_id,mul_one]

public lemma at_finish (x : ℂ) (U : ↑components) :
    ‖A.displacement x U e‖ = dist (A.transform x) (central (A.copy U)).val * jac (A.copy U) := by
  have h : A.transform x - (central (A.copy U)).val =
      (2*(A.trace x e - (A.label U).g e 0))/Shape.slope H := by
    have v : lift H ((A.label U).g e 0) = (central (A.copy U)).val := by
      rw [A.chart U origin,comp_apply,lift_project]
      exact (inverseBranch (central (A.copy U))).center
    rw [← v,transform,lift,lift];ring
  rw [dist_eq_norm,h,norm_div,norm_mul,Complex.norm_two,modulus,Atlas.displacement,norm_div,
    div_eq_iff (norm_pos_iff.mpr (A.size_ne U A.radius)).ne',mul_assoc _ (jac _),A.size_end]
  have p := jac_pos H
  field_simp

end Model

end
end MandelbrotArea.Periods.Perturbation
