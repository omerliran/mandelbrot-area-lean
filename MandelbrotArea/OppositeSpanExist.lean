module

public import MandelbrotArea.OppositeSpanCoord
public import MandelbrotArea.OppositeSpanChange
public import MandelbrotArea.OppositeSpanParts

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
# Comparing the coordinates of separated ideal arcs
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

  {L₁ R₁ L₂ R₂ : ℂ} {q p₁ q₁ : ℝ}

/-- Disjoint closures give three positive radii. The order of the first
two follows by evaluating in the open disk, without an orientation choice. -/
public theorem Oriented.opposed (d : Oriented A L₀ R₀) (e : Oriented J L₁ R₁)
    (s₀ : Disjoint (closure A) (closure J)) :
    ∃ p q k : ℝ, Opposite L₀ R₀ L₁ R₁ p q k := by
  have out : ∀ z ∈ closure J, z ∉ closure A := fun _ h i => disjoint_left.mp s₀ i h
  obtain ⟨q,_,l₁⟩ := d.other_coord e.left (out _ e.left_mem.1)
  obtain ⟨p,h,r₁⟩ := d.other_coord e.right (out _ e.right_mem.1)
  obtain ⟨k,v,k₁⟩ := e.other_coord d.right (disjoint_left.mp s₀ d.right_mem.1)
  have i := (d.miss s₀ e.right_mem.1).symm
  have j := d.miss s₀ e.left_mem.1
  refine ⟨p,q,k,d.toEnds,e.toEnds,i,h,?_,v,l₁,r₁,k₁,j,e.miss s₀.symm d.left_mem.1⟩
  have a := change_chart d.toEnds e.toEnds i j l₁ r₁ k₁
    (d.ne_right center_disk) (e.ne_right center_disk)
  apply across_order v (d.up center_disk)
  rw [← a]
  exact e.up center_disk

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
