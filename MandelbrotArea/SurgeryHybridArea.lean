module

public import MandelbrotArea.SurgeryHybridTransfer
public import MandelbrotArea.PerturbRadius
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Ray.Misc.Complex

/-!
# Center derivatives and area of the full transferred component
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace Hybrid
open Real (circleAverage)
open NeutralCycle
open scoped ComplexConjugate
variable {U G : ↑components} {S W : Set ℂ} {h : ℂ ≃ₜ ℂ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
public theorem area (s : AnalyticOnNhd ℂ f U.val) (i : InjOn f U.val) :
    volume.real (f '' U.val) = ∫ z in U.val, ‖deriv f z‖^2 := by
  have t : ∀ z ∈ U.val, HasFDerivWithinAt f (fderiv ℝ f z) U.val z :=
    fun z h ↦ ((s z h).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have m := (component_open U.property).measurableSet
  have e := integral_image_eq_integral_abs_det_fderiv_smul volume m t i (fun _ ↦ (1:ℝ))
  rw [setIntegral_const,smul_eq_mul,mul_one] at e
  refine e.trans (setIntegral_congr_fun m ?_)
  intro z b
  simp only [Complex.fderiv_det (s z b).differentiableAt,abs_sq,smul_eq_mul,mul_one]

public lemma center_scale (a : AnalyticOnNhd ℂ f U.val)
    (v : EqOn (f ∘ Dirichlet.g U) (Dirichlet.g V) (ball 0 1)) :
    jac V * ‖deriv f (central U)‖ = jac U := by
  have u := mem_ball_self (x:=(0:ℂ)) one_pos
  have d : Dirichlet.g U 0 = (central U).val := (inverseBranch _).center
  have b := ((a _ (chart_mem U u)).differentiableAt.hasDerivAt.comp 0
    ((chart_an U _ u).differentiableAt.hasDerivAt))
  have e := congrArg norm (b.congr_of_eventuallyEq
    (v.eventuallyEq_of_mem (ball_mem_nhds _ one_pos)).symm).deriv
  rw [norm_mul,d] at e
  have y := Perturbation.Atlas.deriv_id U
  have w := Perturbation.Atlas.deriv_id V
  apply mul_right_cancel₀ (right_ne_zero_of_mul (y.trans_ne one_ne_zero))
  rw [mul_assoc,← e,w,y]

/-- Exact scaling at the center and the area of the entire image. -/
public theorem Transfer.measure (s : Transfer U f n) :
    ∃ V : ↑components, period V = n ∧ (central V).val = f (central U) ∧
      f '' U.val = V.val ∧ jac V * ‖deriv f (central U)‖ = jac U ∧
      volume.real V.val = ∫ z in U.val, ‖deriv f z‖^2 := by
  obtain ⟨V,p,h,e,i,a,b⟩ := s.component
  have j : EqOn (f ∘ Dirichlet.g U) (Dirichlet.g V) (ball 0 1) := by
    intro z r
    have q := b (chart_mem U r)
    have u := (chart_inj U) (coord_mem (chart_mem U r)).1 r (coord_mem (chart_mem U r)).2
    exact q.trans (congrArg (Dirichlet.g V) u)
  exact ⟨V,p,h,e,center_scale a j,e ▸ area a i⟩
end Hybrid

end
end MandelbrotArea.Periods.Surgery
