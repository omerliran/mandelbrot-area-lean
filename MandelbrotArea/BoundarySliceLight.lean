module

public import MandelbrotArea.BoundarySliceCross
public import MandelbrotArea.BoundarySliceBaire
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
# Discrete disk fibers force nonempty interior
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
/-- A continuous disk map with discrete point fibers cannot have its
image in a closed nowhere dense set if the two ends have different
real coordinates. -/
public theorem distinct (d : IsClosed E) (h : interior E = ∅)
    (c : ContinuousOn f (closedBall (0:ℂ) 1))
    (m : MapsTo f (closedBall (0:ℂ) 1) E)
    (i : ∀ z ∈ closedBall (0:ℂ) 1, ∀ᶠ w in 𝓝 z, f w = f z → w = z)
    (p : (f (-1)).re < (f 1).re) : False := by
  obtain ⟨r,⟨a,b⟩,v⟩ := line d h p
  let u := fun z ↦ (f z).re - r
  have w : ContinuousOn u (closedBall (0:ℂ) 1) :=
    (Complex.continuous_re.comp_continuousOn c).sub continuousOn_const
  apply crossing w (sub_neg.mpr a) (sub_pos.mpr b)
  intro S s t
  have o : S ⊆ closedBall (0:ℂ) 1 := fun _ e ↦ (s e).1
  have j (z) (e : z ∈ S) : (f z).re = r := sub_eq_zero.mp (s e).2
  have l (z) (e : z ∈ S) (y) (g : y ∈ S) : (f y).im ≤ (f z).im := by
    by_contra! q
    obtain ⟨w,⟨k₁,k₂⟩,n⟩ := v _ _ q
    have f₀ := Complex.continuous_im.comp_continuousOn (c.mono o)
    obtain ⟨x,x₁,x₂⟩ := t.intermediate_value e g f₀ (show w ∈ Icc _ _ from ⟨k₁.le,k₂.le⟩)
    change (f x).im = w at x₂
    rw [← x₂,← j x x₁,Complex.re_add_im] at n
    exact n (m (o x₁))
  have g (x) (e : x ∈ S) (y) (a : y ∈ S) : f y = f x :=
    Complex.ext ((j _ a).trans (j _ e).symm) (le_antisymm (l _ e _ a) (l _ a _ e))
  apply t.isDiscrete_iff_subsingleton.mp
  refine IsDiscrete.of_nhdsWithin fun z e ↦ ?_
  rw [le_pure_iff]
  filter_upwards [(i z (o e)).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y k w
  exact k (g _ e _ w)

end LevelLine
end
end MandelbrotArea.Periods.Parapuzzle
