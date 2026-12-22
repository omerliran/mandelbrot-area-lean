module

public import MandelbrotArea.SurgeryHybridRigidity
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

/-!
# A continuous transfer bijects full components with the exact period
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
/-- Preservation of multiplier values at a given iterate throughout
one component. No global injectivity is assumed of the transfer. -/
@[expose] public def Transfer (U : ↑components) (f : ℂ → ℂ) (n : ℕ) :=
  ContinuousOn f U.val ∧ ∀ x ∈ U.val, ∀ w : ℂ, ‖w‖ < 1 →
    Carries x (period U) w → Carries (f x) n w

public lemma chart_mem (U : ↑components) : MapsTo (Dirichlet.g U) (ball 0 1) U.val :=
  mapsTo_iff_image_subset.mpr (Dirichlet.image U).subset

public lemma chart_an (U : ↑components) : AnalyticOnNhd ℂ (Dirichlet.g U) (ball 0 1) :=
  (inverseBranch _).analytic

public lemma chart_inj (U : ↑components) : InjOn (Dirichlet.g U) (ball 0 1) :=
  (inverseBranch _).injective

public theorem Transfer.chart (s : Transfer U f n) :
    ∃ V : ↑components, period V = n ∧ (central V).val = f (central U) ∧
      EqOn (f ∘ Dirichlet.g U) (Dirichlet.g V) (ball 0 1) := by
  have j := rigidity (s.1.comp (chart_an U).continuousOn (chart_mem U)) (fun w v ↦
    s.2 _ (chart_mem U v) w (mem_ball_zero_iff.mp v) (standard U v))
  have k : Dirichlet.g U 0 = (central U).val := (inverseBranch _).center
  simpa only [comp_apply,k] using j

/-- Exact identification, surjectivity, injectivity and analyticity are
conclusions, even for a merely continuous transfer. -/
public theorem Transfer.component (s : Transfer U f n) :
    ∃ V : ↑components, period V = n ∧ (central V).val = f (central U) ∧
      f '' U.val = V.val ∧ InjOn f U.val ∧ AnalyticOnNhd ℂ f U.val ∧
      EqOn f (Dirichlet.g V ∘ coord U) U.val := by
  obtain ⟨V,p,h,j⟩ := s.chart
  have u : EqOn f (Dirichlet.g V ∘ coord U) U.val := by
    intro x b
    exact (congrArg f (coord_mem b).2.symm).trans (j (coord_mem b).1)
  refine ⟨V,p,h,?_,?_,?_,u⟩
  · rw [← Dirichlet.image U,← image_comp,image_congr j,Dirichlet.image]
  · intro x a y b q
    have r := (chart_inj V) (coord_mem a).1 (coord_mem b).1
      ((u a).symm.trans (q.trans (u b)))
    exact (coord_mem a).2.symm.trans ((congrArg _ r).trans (coord_mem b).2)
  intro x b
  apply ((chart_an V _ (coord_mem b).1).comp (coord_an U _ b)).congr
  exact (u.eventuallyEq_of_mem ((component_open U.property).mem_nhds b)).symm
end Hybrid

end
end MandelbrotArea.Periods.Surgery
