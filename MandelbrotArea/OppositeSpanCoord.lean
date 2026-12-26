module

public import MandelbrotArea.OppositeSpanBasic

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
# Distinguished and opposite real coordinates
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

public theorem Oriented.positive_iff (d : Oriented A L₀ R₀) (v₀ : z ≠ R₀) :
    z ∈ A ↔ ∃ t : ℝ, 0 < t ∧ target L₀ R₀ z = t := by
  refine ⟨d.axis_pos z,?_⟩
  rintro ⟨t,h,e⟩
  have m := d.source_mem h
  rw [← e,d.undo v₀] at m
  exact m

public theorem Oriented.other_coord (d : Oriented A L₀ R₀) (m : ‖z‖ = 1)
    (h : z ∉ closure A) : ∃ t : ℝ, 0 < t ∧ target L₀ R₀ z = -(t:ℂ) := by
  obtain ⟨s,i,e⟩ := d.negative m h
  exact ⟨-s,neg_pos.mpr i,by rw [Complex.ofReal_neg,neg_neg,e]⟩

/-- The whole opposite closed interval misses the pole. -/
public theorem Oriented.miss (d : Oriented A L₀ R₀) (v₀ : Disjoint (closure A) (closure J))
    (m : z ∈ closure J) : z ≠ R₀ :=
  fun e => disjoint_left.mp v₀ (e.symm ▸ d.right_mem.1) m

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
