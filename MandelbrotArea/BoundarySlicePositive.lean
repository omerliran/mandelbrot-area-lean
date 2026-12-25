module

public import MandelbrotArea.BoundarySliceArea
public import MandelbrotArea.DiskIndexRoot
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
# Interior labels imply slice analyticity across the boundary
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
/-- A slice confined to a closed target, analytic over its interior
and with discrete fibers, maps every interior point to the interior. -/
public theorem inside (d : IsClosed E) (j : U ∈ 𝓝 x) (c : ContinuousOn f U)
    (m : MapsTo f U E) (i : ∀ z ∈ U, ∀ᶠ w in 𝓝 z, f w = f z → w = z)
    (a : ∀ z ∈ U, f z ∈ interior E → AnalyticAt ℂ f z) : f x ∈ interior E := by
  have v : x ∈ closure (f ⁻¹' interior E) := by
    by_contra g
    have h := isClosed_closure.isOpen_compl.mem_nhds g
    apply no_open isClosed_frontier (interior_frontier d) (inter_mem j h)
      (c.mono inter_subset_left)
    · exact fun _ e ↦ ⟨subset_closure (m e.1),fun l ↦ e.2 (subset_closure l)⟩
    exact fun _ e ↦ i _ e.1
  obtain ⟨n,p,b⟩ := positive_of_centers j c (m (mem_of_mem_nhds j))
    interior_subset (fun _ e _ ↦ i _ e) a (Or.inr v)
  obtain ⟨R,l,k⟩ := b.circle
  obtain ⟨r,o,u⟩ := nhds_basis_closedBall.mem_iff.mp j
  have y := lt_min l o
  have z := (closedBall_subset_closedBall (min_le_right R r)).trans u
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(k _ y (min_le_left _ _)).covers y p (c.mono z)] with v w
  obtain ⟨a,h,rfl⟩ := w
  exact m (z (ball_subset_closedBall h))

/-- Analytic equations for the fibers suffice to recover analyticity
on a connected vertical disk even if the base label is on the boundary. -/
public theorem stable {F : ℂ → ℂ → ℂ} (d : IsClosed E)
    (o : IsOpen U) (b : IsPreconnected U) (j : x ∈ U) (c : ContinuousOn (F a) U)
    (m : MapsTo (F a) U E) (k : ∀ y ∈ U, CutAt (Fiber F (F a y)) a y)
    (n : ∀ z ∈ U, F a z ∈ interior E → AnalyticAt ℂ (F a) z) :
    AnalyticAt ℂ (F a) x := by
  by_cases v : ∀ z ∈ U, F a z = F a x
  · exact (analyticAt_const (v:=F a x)).congr (o.eventually_mem j |>.mono
      fun z i ↦ (v z i).symm)
  push Not at v
  apply n _ j
  apply inside d (o.mem_nhds j) c m _ n
  intro z i
  apply isolated_vertical o b c _ _ i
  · intro w l y
    rw [← y]
    exact k w l
  obtain ⟨t,p,q⟩ := v
  by_cases r : F a z = F a x
  · exact ⟨t,p,by rwa [r]⟩
  exact ⟨x,j,Ne.symm r⟩

end LevelLine
end
end MandelbrotArea.Periods.Parapuzzle
