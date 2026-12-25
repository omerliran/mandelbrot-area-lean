module

public import MandelbrotArea.BoundarySliceTurn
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
# Vertical sections of a closed set of empty interior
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
/-- A generic vertical line meets a closed set of empty interior in
a subset containing no interval. -/
public theorem line (d : IsClosed E) (h : interior E = ∅) (e : s < t) :
    ∃ r ∈ Ioo s t, ∀ x y : ℝ, x < y →
      ∃ u ∈ Ioo x y, (r:ℂ) + u * I ∉ E := by
  let A := {v : ℚ × ℚ // v.1 < v.2}
  let U := fun a : A ↦ {r : ℝ | ∃ u ∈ Ioo (a.1.1:ℝ) (a.1.2:ℝ), (r:ℂ) + u * I ∉ E}
  have o (a : A) : IsOpen (U a) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro r ⟨v,k,m⟩
    have b : ContinuousAt (fun x : ℝ ↦ (x:ℂ) + v * I) r := by fun_prop
    filter_upwards [b.eventually (d.isOpen_compl.eventually_mem m)] with x u
    exact ⟨v,k,u⟩
  have l : Dense Eᶜ := by rw [dense_iff_closure_eq,closure_compl,h,compl_empty]
  have m (a : A) : Dense (U a) := by
    refine dense_iff_inter_open.mpr fun V j n ↦ ?_
    obtain ⟨r,g⟩ := n
    have p : (a.1.1:ℝ) < (a.1.2:ℝ) := by exact_mod_cast a.2
    obtain ⟨v,k⟩ := exists_between p
    let S := (Complex.re ⁻¹' V) ∩ Complex.im ⁻¹' Ioo (a.1.1:ℝ) (a.1.2:ℝ)
    have f : IsOpen S := (j.preimage Complex.continuous_re).inter
      (isOpen_Ioo.preimage Complex.continuous_im)
    have b : S.Nonempty := ⟨(r:ℂ)+v*I,by simpa using g,by simpa [mem_Ioo] using k⟩
    obtain ⟨z,y,u,w⟩ := l.exists_mem_open f b
    exact ⟨z.re,u,z.im,w,by rw [Complex.re_add_im];exact y⟩
  obtain ⟨r,b,j⟩ := (dense_iInter_of_isOpen o m).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr e)
  refine ⟨r,j,fun x y v ↦ ?_⟩
  obtain ⟨p,g,k⟩ := exists_rat_btwn v
  obtain ⟨q,i,n⟩ := exists_rat_btwn k
  have w : p < q := by exact_mod_cast i
  obtain ⟨z,⟨a,c⟩,u⟩ := mem_iInter.mp b (⟨(p,q),w⟩ : A)
  exact ⟨z,⟨g.trans a,c.trans n⟩,u⟩

end LevelLine
end
end MandelbrotArea.Periods.Parapuzzle
