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
# Separating the upper and lower traces on a compact level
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
public lemma ends (m : z ∈ sphere (0:ℂ) 1) (e : z.im = 0) : z = -1 ∨ z = 1 := by
  have h : (z.re:ℂ) = z := by simpa [e] using Complex.re_add_im z
  have v : |z.re| = 1 := by
    rw [← Real.norm_eq_abs,← Complex.norm_real,h]
    simpa [mem_sphere] using m
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp v with l|l
  · right
    exact h.symm.trans (by rw [l,Complex.ofReal_one])
  left
  exact h.symm.trans (by rw [l,Complex.ofReal_neg,Complex.ofReal_one])

/-- On a totally disconnected compact level missing the two ends, a
continuous sign can agree with the imaginary coordinate on the circle. -/
public lemma sign (k : IsCompact S) (t : IsTotallyDisconnected S)
    (m : (-1:ℂ) ∉ S) (p : (1:ℂ) ∉ S) :
    ∃ h : ℂ → ℝ, Continuous h ∧ (∀ z ∈ S, h z ≠ 0) ∧
      ∀ z ∈ S, z ∈ sphere (0:ℂ) 1 → 0 < h z * z.im := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp k
  have : TotallyDisconnectedSpace S := totallyDisconnectedSpace_subtype_iff.mpr t
  let A := {z : S | z.val ∈ sphere (0:ℂ) 1 ∧ 0 ≤ z.val.im}
  let B := {z : S | z.val ∈ sphere (0:ℂ) 1 ∧ z.val.im ≤ 0}
  have a : IsClosed A := (isClosed_sphere.preimage continuous_subtype_val).inter
    (isClosed_le continuous_const (Complex.continuous_im.comp continuous_subtype_val))
  have b : IsClosed B := (isClosed_sphere.preimage continuous_subtype_val).inter
    (isClosed_le (Complex.continuous_im.comp continuous_subtype_val) continuous_const)
  have d : A ⊆ Bᶜ := by
    intro z v i
    rcases ends v.1 (le_antisymm i.2 v.2) with e|e
    · exact m (e ▸ z.property)
    exact p (e ▸ z.property)
  obtain ⟨C,c,y,v⟩ := exists_clopen_of_closed_subset_open a b.isOpen_compl d
  have l : Disjoint (Subtype.val '' Cᶜ : Set ℂ) (Subtype.val '' C) :=
    Set.disjoint_left.mpr fun _ ⟨x,i,e⟩ ⟨y,j,h⟩ ↦ i ((Subtype.val_injective (e.trans h.symm)).symm ▸ j)
  obtain ⟨f,g,i,_⟩ := exists_continuous_zero_one_of_isClosed
    (c.isOpen.isClosed_compl.isCompact.image continuous_subtype_val).isClosed
    (c.isClosed.isCompact.image continuous_subtype_val).isClosed l
  have pos (z : S) (j : z ∈ C) : f z = 1 := i ⟨z,j,rfl⟩
  have neg (z : S) (j : z ∉ C) : f z = 0 := g ⟨z,j,rfl⟩
  refine ⟨fun z ↦ 2 * f z - 1,by fun_prop,?_,?_⟩
  · intro z j
    change 2 * f z - 1 ≠ 0
    by_cases o : (⟨z,j⟩ : S) ∈ C
    · rw [show f z = 1 from pos ⟨z,j⟩ o];norm_num
    rw [show f z = 0 from neg ⟨z,j⟩ o];norm_num
  intro z j r
  change 0 < (2 * f z - 1) * z.im
  by_cases o : (⟨z,j⟩ : S) ∈ C
  · have q : 0 < z.im := lt_of_not_ge fun b ↦ v o ⟨r,b⟩
    rw [show f z = 1 from pos ⟨z,j⟩ o];linarith
  have q : z.im < 0 := lt_of_not_ge fun b ↦ o (y ⟨r,b⟩)
  rw [show f z = 0 from neg ⟨z,j⟩ o];linarith

end LevelLine
end
end MandelbrotArea.Periods.Parapuzzle
