module

public import MandelbrotArea.SeamLiftControl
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
/-!
# An adjustment supported in the regular part of the original return
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Seam
open Renorm Renorm.Recurrence Extremal Motion
open OrbitPatch
open Gluing Rim DiskIndex Corridor
open MandelbrotArea.Periods.Parapuzzle.Collar
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {H : ℂ → ℂ ≃ₜ ℂ} {ι : Type} [TopologicalSpace ι] {s : ι} {F G : ι → ℂ → ℂ} {φ ψ : ℂ → ℂ}
variable {D : Set (ℂ × ℂ)} {W Y : Set ℂ} {P : ℂ × ℂ → ℂ → ℂ} {J : ℂ → ℂ → ℂ} {p : ℂ × ℂ}
variable {L : ℂ → Set ℂ}
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
  {u : Z} {A : Z → ℂ → ℂ}
variable {ρ : ℂ → ℂ} {B₀ : (ℂ × ℂ) × ℂ → ℂ}
variable {Δ : ℂ × ℂ → ℂ → ℂ}

/-- The displacement of a deformation, confined to a collar U of S. -/
public structure Adjustment (P : ℂ × ℂ → ℂ → ℂ) (p : ℂ × ℂ) (S U : Set ℂ)
    (Δ : ℂ × ℂ → ℂ → ℂ) : Prop where
  base : ∀ z, Δ p z = 0
  away : ∀ z ∉ U, ∀ᶠ y in 𝓝 z, ∀ t, Δ t y = 0
  jet : ∀ z, ∀ᶠ y : (ℂ × ℂ) × ℂ in 𝓝 (p,z), Jet Δ y.1 y.2
  match_near : ∀ z ∈ S, ∀ᶠ y : (ℂ × ℂ) × ℂ in 𝓝 (p,z),
    P y.1 (y.2 + Δ y.1 y.2) = P p y.2

/-- Anywhere the base map has no critical point there is a single
choice of lift on a neighborhood of the entire compact seam. -/
public theorem adjust (d : Region P D W T) (m : p ∈ D)
    (k : IsCompact S) (o : IsOpen U) (i : S ⊆ U) (b : U ⊆ W)
    (r : ∀ z ∈ U, deriv (P p) z ≠ 0) :
    ∃ Δ, Adjustment P p S U Δ := by
  have c : ∀ᶠ t in 𝓝 p, ContinuousOn (P t) (closure W) := by
    filter_upwards [d.domain.eventually_mem m] with t j
    intro z v
    exact ((d.joint _ j _ v).continuousAt.comp_of_eq
      (continuousAt_const.prodMk continuousAt_id) rfl).continuousWithinAt
  obtain ⟨J,h⟩ := lift d.compact c
  obtain ⟨ρ,a,w,u⟩ := cutoff k o i
  let B := fun y : (ℂ × ℂ) × ℂ ↦ J y - y.2
  have l (z) (v : z ∈ U) := h z
    (interior_maximal subset_closure d.buffer (b v)) (d.joint _ m _ (subset_closure (b v)))
    (r _ v)
  have y (z) (j : z ∉ U) : ∀ᶠ x in 𝓝 z, ∀ t, taper ρ B t x = 0 := by
    filter_upwards [u z j] with x v
    simp [taper,v]
  refine ⟨taper ρ B,?_,y,?_,?_⟩
  · intro z
    by_cases j : z ∈ U
    · simp [taper,B,(l _ j).1]
    exact (y _ j).self_of_nhds _
  · intro z
    by_cases j : z ∈ U
    · have d : AnalyticAt ℂ B (p,z) := (l _ j).2.1.fun_sub analyticAt_snd
      exact d.eventually_analyticAt.mono fun _ s ↦ parameter s a
    filter_upwards [continuousAt_snd.eventually (eventually_eventually_nhds.mpr (y z j))]
      with v t
    exact (zero t).1
  intro z v
  filter_upwards [(l z (i v)).2.2,continuousAt_snd.eventually (w _ v)] with x e j
  simpa [taper,j,B] using e

end Seam
end
end MandelbrotArea.Periods.Parapuzzle
