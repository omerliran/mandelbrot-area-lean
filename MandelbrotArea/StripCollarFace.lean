module

public import MandelbrotArea.StripCollarProject

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

public import Ray.Schwarz.Mobius
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Convex.Contractible

public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Complex.AbsMax
public import Ray.Analytic.ConjConj
public import Mathlib.Topology.Piecewise

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Physical boundary of a normalized strip
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {U V W B D : Set ℂ} {a b c x y z w : ℂ} {r s t : ℝ} {P Q f g h φ ψ : ℂ → ℂ}
  {ι : Type} {L : Ultrafilter ι} {F H : ι → ℂ → ℂ}

  {R ε : ℝ} {C u v : ℂ → ℂ}

  {δ : ℝ} {A J : Set ℂ}

  {l h₀ α β : ℝ}

  {L₀ R₀ : ℂ}

  {k a₀ : ℝ}

  {p η : ℝ}

public theorem EndLift.rim (a : EndLift P C ε u) (c₀ : Port U C R ε)
    (p₀ : Projection U P) (i : x ∈ axis) : rimValue P (u x) = C (wind x) := by
  obtain ⟨f,r₀,_,e,q⟩ := a.extension c₀ p₀ i
  exact (rim_of_extension (mem_closedBall_zero_iff.mpr (a.unit x i).le) r₀ q).trans e

public theorem Circuit.base_image (d : Circuit P u ε L₀ R₀ k g) :
    adjust L₀ R₀ u '' axis = axis := by
  rw [adjust,Set.image_comp]
  exact d.ordered.axis_bij.image_eq

/-- The physical boundary and the low strip both retain the original
annular parametrization. -/
public theorem Circuit.project_closed (d : Circuit P u ε L₀ R₀ k g)
    (p₀ : Projection U P) (a : EndLift P C ε u) (c₀ : Port U C R ε)
    (i : z ∈ band ε ∪ axis) :
    projectStrip P L₀ R₀ (adjust L₀ R₀ u z) = C (wind z) := by
  rcases i with i|i
  · exact d.project_adjust p₀ a i
  rw [projectStrip,adjust,comp_apply,comp_apply,
    d.ordered.axis_inv.1 (mem_image_of_mem u i),a.rim c₀ p₀ i]

public theorem Circuit.boundary (d : Circuit P u ε L₀ R₀ k g)
    (p₀ : Projection U P) (a : EndLift P C ε u) (c₀ : Port U C R ε) :
    projectStrip P L₀ R₀ '' axis = C '' sphere 0 1 := by
  conv_lhs => rw [← d.base_image]
  rw [← Set.image_comp]
  apply Subset.antisymm
  · rintro _ ⟨x,h,rfl⟩
    exact ⟨_,mem_sphere_zero_iff_norm.mpr (wind_unit h),
      (d.project_closed p₀ a c₀ (.inr h)).symm⟩
  rintro _ ⟨z,j,rfl⟩
  obtain ⟨x,b₀,rfl⟩ := wind_onto (mem_sphere_zero_iff_norm.mp j)
  exact ⟨x,b₀,d.project_closed p₀ a c₀ (.inr b₀)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
