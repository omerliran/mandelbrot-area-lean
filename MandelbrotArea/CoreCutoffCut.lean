module

public import MandelbrotArea.CoreCutoffMask
public import MandelbrotArea.CoreCutoffMiddle
public import MandelbrotArea.CoreCutoffNear
public import MandelbrotArea.CoreCutoffSeparate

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

public import Ray.Schwarz.SchwarzPick

public import Mathlib.MeasureTheory.Function.Jacobian

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A smooth field on the entire plane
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

  {Idx : Type} {𝒞 : Idx → ℂ → ℂ} {Rₛ eₛ : Idx → ℝ} {i j : Idx}


  {H₀ H₁ : ℂ → ℝ} {A₀ : ℂ}
  {J₀ Lₛ : ℂ → ℂ}

  {G B₀ : ℂ → ℂ}
  {N T : Set ℂ} {χ : ℂ → ℝ}

/-- One inner cutoff works simultaneously for all ends. -/
public theorem Layout.inner [Finite Idx] (S : Layout Idx) : ∃ χ, InnerCut S χ := by
  have h : Disjoint S.regionᶜ (S.core ∪ S.middle) := by
    apply Set.disjoint_left.mpr
    intro x e m
    rcases m with b | b
    · exact e b.1
    · exact e (S.middle_in b)
  obtain ⟨χ,c,k,l⟩ := smooth_separate S.domain.isClosed_compl
    (S.core_closed.union S.middle_compact.isClosed) h
  exact ⟨χ,c,k,fun z i => l z (.inl i),fun z i => (l z (.inr i)).self_of_nhds⟩

public theorem InnerCut.smooth_mask {S : Layout Idx} (h : InnerCut S χ) (s : ℝ) (z : ℂ) :
    ContDiffAt ℝ 1 (masked S.proj s χ) z := by
  by_cases j : z ∈ S.region
  · exact h.smooth.contDiffAt.smul (S.cover.weighted_smooth S.domain s j)
  · exact contDiffAt_const.congr_of_eventuallyEq (h.off s j)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
