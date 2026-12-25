module

public import MandelbrotArea.PlaneCoefficientPin
public import MandelbrotArea.PointwiseSplit
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Schwarz.Mobius
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Ray.Analytic.Holomorphic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Piecewise
import Ray.Hartogs.Hartogs
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Integral.Average

import Ray.Multibrot.Basic
import Ray.Multibrot.Isomorphism
import Ray.Misc.Cobounded
import Mathlib.Topology.InductiveDimension.Classes
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Separation.Regular

/-!
# Attracting components are preserved by limit paths
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Sink
open DiskIndex
variable {c x y z w a b : ℂ} {r R s t : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {u h : ℂ → ℝ} {n : ℕ}
open Renorm Gluing Corridor Seam
variable {P : ℂ × ℂ → ℂ → ℂ} {D : Set (ℂ × ℂ)} {p q : ℂ × ℂ} {H : ℂ ≃ₜ ℂ}
  {W : Set ℂ} {k : ℕ} {μ : ℂ} {u₀ : ↑centers}
/-- Two quadratic parameters joined by a holomorphic disk of constant
potential, with both marked times in its interior. -/
@[expose] public def Path (a b : ℂ) : Prop :=
  ∃ (r : ℝ) (f : ℂ → ℂ), (1:ℂ) ∈ ball (0:ℂ) r ∧
    AnalyticOnNhd ℂ f (ball (0:ℂ) r) ∧ f 0 = a ∧ f 1 = b ∧
    ∀ t ∈ ball (0:ℂ) r, paramPotential (f t) = paramPotential a

public lemma Path.identify (h : Path a b) (d : a ∉ interior M ∨ b ∉ interior M) :
    a = b := by
  obtain ⟨r,f,i,g,x,y,m⟩ := h
  have t := mem_ball_self (x:=(0:ℂ)) (pos_of_mem_ball i)
  rcases d with v|v
  · have l := Variation.constant g m t i (by rwa [x])
    rwa [x,y,eq_comm] at l
  have l := Variation.constant g m i t (by rwa [y])
  rwa [x,y] at l

public lemma Path.component (h : Path a b) (d : a ∈ (componentOf u₀).val) :
    b ∈ (componentOf u₀).val := by
  obtain ⟨r,f,i,g,x,y,m⟩ := h
  have p := mem_ball_self (x:=(0:ℂ)) (pos_of_mem_ball i)
  have n : a ∈ interior M := interior_maximal (component_sub (componentOf u₀))
    (component_open (componentOf u₀).property) d
  have e : f '' ball (0:ℂ) r ⊆ interior M := by
    rintro _ ⟨z,w,rfl⟩
    by_contra k
    rw [← x,Variation.constant g m w p k] at n
    exact k n
  have u := ReturnRatio.saturated u₀ ((convex_ball _ _).isPreconnected.image f g.continuousOn)
    e ⟨a,⟨0,p,x⟩,d⟩
  exact u ⟨1,i,y⟩

/-- No sequence from another component can approach this marked
parameter, even before continuity of its straightening is known. -/
public lemma stay {α : Type} [TopologicalSpace α] {q : α} {χ : α → ℂ}
    (h : ∀ l : Ultrafilter α, (l : Filter α) ≤ 𝓝 q →
      ∃ v : ℂ, Tendsto χ (l : Filter α) (𝓝 v) ∧ Path (χ q) v)
    (d : χ q ∈ (componentOf u₀).val) :
    ∀ᶠ t in 𝓝 q, χ t ∈ (componentOf u₀).val := by
  by_contra k
  let E := (χ ⁻¹' (componentOf u₀).val)ᶜ
  have i : q ∈ closure E := by
    rw [show E = (χ ⁻¹' (componentOf u₀).val)ᶜ from rfl,closure_compl]
    exact fun j ↦ k (mem_interior_iff_mem_nhds.mp j)
  have := mem_closure_iff_nhdsWithin_neBot.mp i
  let l := Ultrafilter.of (𝓝[E] q)
  have m : (l : Filter α) ≤ 𝓝[E] q := Ultrafilter.of_le _
  obtain ⟨v,g,j⟩ := h l (m.trans nhdsWithin_le_nhds)
  have y : ∀ᶠ x in (l : Filter α), x ∈ E := m self_mem_nhdsWithin
  obtain ⟨_,o,u⟩ := (y.and (g.eventually ((component_open (componentOf u₀).property).eventually_mem
    (j.component d)))).exists
  exact o u

end Sink
end
end MandelbrotArea.Periods.Parapuzzle
