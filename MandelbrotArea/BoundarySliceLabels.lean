module

public import MandelbrotArea.BoundarySlicePositive
public import MandelbrotArea.NormalFamilyBoundary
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
# Reduction to complex lines over interior labels
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace LevelLine
open DiskIndex
variable {c x y z w a b : ℂ} {r R s t : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {u h : ℂ → ℝ} {n : ℕ}
open Corridor Renorm Gluing Temperate OneDimension
variable {D : Set (ℂ × ℂ)} {W : Set ℂ} {P : ℂ × ℂ → ℂ → ℂ} {J : ℂ → ℂ → ℂ}

/-- Only holomorphy at labels in the actual interior of M is needed.
There is no requirement about the type of a boundary label. -/
@[expose] public def Axes (J : ℂ → ℂ → ℂ) (p : ℂ × ℂ) : Prop :=
  AnalyticAt ℂ (fun a ↦ J a p.2) p.1 ∧ AnalyticAt ℂ (J p.1) p.2

public theorem labels (o : IsOpen D)
    (c : ∀ p ∈ D, ∃ A : ℂ ≃ₜ ℂ, Principal (P p) (W ∩ P p ⁻¹' T) (J p.1 p.2) A)
    (k : ∀ p ∈ D, J p.1 p.2 ∈ M → CutAt (Fiber J (J p.1 p.2)) p.1 p.2)
    (b : ∀ p ∈ D, Temperate.Cluster (uncurry J) p)
    (a : ∀ p ∈ D, J p.1 p.2 ∈ interior M → Axes J p) : Labels P W T J D := by
  have d (p) (j : p ∈ D) : ContinuousAt (uncurry J) p := by
    by_cases l : uncurry J p ∈ interior M
    · have v := mem_interior_iff_mem_nhds.mp ((b p j).inside l)
      have y : ∀ᶠ q in 𝓝 p, Axes J q := by
        filter_upwards [o.eventually_mem j,v] with q i w
        exact a q i w
      exact (Pair.hartogs_at (f:=uncurry J) (y.mono fun _ i ↦ i.1)
        (y.mono fun _ i ↦ i.2)).continuousAt
    exact (b p j).boundary l
  refine ⟨c,fun p j ↦ (d p j).continuousWithinAt,k,?_⟩
  rintro ⟨x,y⟩ m n
  have v : ∀ᶠ z in 𝓝 y, (x,z) ∈ D := (continuousAt_const.prodMk continuousAt_id).eventually
    (o.eventually_mem m)
  obtain ⟨r,l,w⟩ := Metric.mem_nhds_iff.mp (inter_mem (show {z | (x,z) ∈ D} ∈ 𝓝 y from v)
    (mem_interior_iff_mem_nhds.mp n))
  have e (z) (s : z ∈ ball y r) : (x,z) ∈ D := (w s).1
  have u : ContinuousOn (J x) (ball y r) := fun z s ↦
    ((d _ (e z s)).comp_of_eq (f:=fun t ↦ (x,t))
      (continuousAt_const.prodMk continuousAt_id) rfl).continuousWithinAt
  have g : IsClosed M := by rw [M_eq_multibrot];exact isCompact_multibrot.isClosed
  exact stable (F:=J) g isOpen_ball (convex_ball _ _).isPreconnected
    (mem_ball_self l) u (fun _ s ↦ (w s).2) (fun z s ↦ k _ (e _ s) (w s).2)
    (fun _ s h ↦ (a _ (e _ s) h).2)

end LevelLine
end
end MandelbrotArea.Periods.Parapuzzle
