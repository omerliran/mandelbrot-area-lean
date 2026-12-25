module

public import MandelbrotArea.AttractingLabelCycle
public import MandelbrotArea.AttractingLabelPersist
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
# Holomorphy of straightening at attracting parameters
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
variable {χ : ℂ × ℂ → ℂ}

/-- The marking is jointly analytic at an attracting label. Compactness
need only preserve the component. All differential calculations are made
in the actual charts on the original finite orbit. -/
public theorem attracting_germ (d : Region P D W T) (m : q ∈ D)
    (a : χ q ∈ attracting)
    (b : ∀ᶠ t in 𝓝 q, ∃ H : ℂ ≃ₜ ℂ, Principal (P t) (W ∩ P t ⁻¹' T) (χ t) H)
    (h : ∀ l : Ultrafilter (ℂ × ℂ), (l : Filter (ℂ × ℂ)) ≤ 𝓝 q →
      ∃ v : ℂ, Tendsto χ (l : Filter (ℂ × ℂ)) (𝓝 v) ∧ Path (χ q) v) :
    AnalyticAt ℂ χ q := by
  obtain ⟨u,g⟩ := ReturnRatio.belongs a
  obtain ⟨w,e⟩ := chart u g
  obtain ⟨H,r⟩ := b.self_of_nhds
  obtain ⟨x,i,v,j⟩ := marked r e
  have s : x ∈ filled (P q) W := by rw [← d.filled_eq];exact interior_subset i
  have y : AnalyticAt ℂ ((P q)^[index u+1]) x :=
    (steps d m s (index u+1)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have l := (read r i j y.differentiableAt).2
  rw [v] at l
  obtain ⟨μ,z,n⟩ := e.derivative
  have k := z.unique (state _ _ _).2
  obtain ⟨β,o,f,t⟩ := persist d m s e.pos j (by rwa [l,← k])
  apply (((inverseBranch u).analytic _ (mem_ball_zero_iff.mpr f)).comp o).congr
  filter_upwards [b,stay h g,t] with p f₁ f₂ f₃
  obtain ⟨H₁,e₁⟩ := f₁
  obtain ⟨x₁,w₁,m₁,b₁,n₁⟩ := f₃
  rw [← d.filled_eq] at w₁
  obtain ⟨q₁,k₁⟩ := read e₁ w₁ m₁ b₁.differentiableAt
  rw [b₁.deriv] at k₁
  have c : Attracts (χ p) (H₁ x₁) (index u+1) :=
    ⟨e.pos,q₁,β p,by rw [k₁];exact (state _ _ _).2,n₁⟩
  rw [Function.comp_apply,k₁,recover u f₂ c]

end Sink
end
end MandelbrotArea.Periods.Parapuzzle
