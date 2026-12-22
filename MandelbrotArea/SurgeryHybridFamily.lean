module

public import MandelbrotArea.SurgeryHybridConformal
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
# Component matching for continuous families of filled-set conjugacies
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
/-- Usual formulation on a small filled set. The core conjugacy
equation suffices on that set, without any information on a collar. -/
public theorem from_image (e : h '' S = Julia.body w)
    (d : DifferentiableOn ℂ h (interior S))
    (v : ∀ z ∈ S, h ((quad c)^[n] z) = quad w (h z)) :
    ConformalOnFilled c n w h := by
  have a : h ⁻¹' Julia.body w = S := by rw [← e,preimage_image_eq _ h.injective]
  refine ⟨a.symm ▸ d,fun z u ↦ v z ?_⟩
  rwa [← a]

/-- No parameter regularity is needed of the chosen dynamical
conjugacies. The parameter map itself need only be continuous. -/
public theorem transfer (a : ContinuousOn f U.val)
    (u : ∀ w ∈ U.val, ∃ h : ℂ ≃ₜ ℂ, ConformalOnFilled (f w) n w h) :
    Transfer U f (n*period U) := by
  refine ⟨a,?_⟩
  intro w m z p b
  obtain ⟨h,d⟩ := u w m
  exact d.carry b p

/-- Component identification in a family of filled-set conjugacies. -/
public theorem family (a : ContinuousOn f W)
    (u : ∀ w ∈ W, ∃ S : Set ℂ, ∃ h : ℂ ≃ₜ ℂ, h '' S = Julia.body w ∧
      DifferentiableOn ℂ h (interior S) ∧
      ∀ z ∈ S, h ((quad (f w))^[n] z) = quad w (h z))
    (U : ↑components) (v : U.val ⊆ W) :
    ∃ V : ↑components, period V = n * period U ∧ (central V).val = f (central U) ∧
      f '' U.val = V.val ∧ InjOn f U.val ∧ AnalyticOnNhd ℂ f U.val ∧
      EqOn f (Dirichlet.g V ∘ coord U) U.val ∧
      jac V * ‖deriv f (central U)‖ = jac U ∧
      volume.real V.val = ∫ z in U.val, ‖deriv f z‖^2 := by
  have y : Transfer U f (n*period U) := by
    apply transfer (a.mono v)
    intro w b
    obtain ⟨S,h,e,d,t⟩ := u w (v b)
    exact ⟨h,from_image e d t⟩
  obtain ⟨V,p,r,j,i,b,g⟩ := y.component
  obtain ⟨G,_,_,l,q,k⟩ := y.measure
  have t : G = V := Subtype.ext (l.symm.trans j)
  subst G
  exact ⟨V,p,r,j,i,b,g,q,k⟩
end Hybrid

end
end MandelbrotArea.Periods.Surgery
