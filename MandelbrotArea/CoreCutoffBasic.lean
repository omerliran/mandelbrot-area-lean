module

public import MandelbrotArea.StripFluxMain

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
# Smooth separation of the holes and the core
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

/-- The projected middle curves. No injectivity on their boundary is
required to construct the cutoff. -/
@[expose] public def Layout.middle (S : Layout Idx) : Set ℂ :=
  ⋃ i, range (fun t => S.strip i (hline (1/2) t))

public theorem Layout.middle_point (S : Layout Idx) (i : Idx) (t : ℝ) :
    S.strip i (hline (1/2) t) ∈ S.middle :=
  mem_iUnion.mpr ⟨i,t,rfl⟩

public theorem Layout.middle_in (S : Layout Idx) : S.middle ⊆ S.region := by
  intro z e
  obtain ⟨i,t,rfl⟩ := mem_iUnion.mp e
  exact S.strip_in i (hline_in (by constructor <;> norm_num) t)

public theorem Layout.holes_compact [Finite Idx] (S : Layout Idx) : IsCompact S.regionᶜ := by
  rw [S.holes]
  refine isCompact_iUnion fun i => (isCompact_closedBall _ _).image_of_continuousOn ?_
  exact (S.collars.port i).analytic.continuousOn.mono
    (closedBall_subset_ball (S.collars.port i).large)

/-- Values of the cutoff that stay constant on neighborhoods will
control its derivative on the core and make extension by zero smooth. -/
public structure InnerCut (S : Layout Idx) (χ : ℂ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 χ
  near_holes : ∀ z ∈ S.regionᶜ, ∀ᶠ w in 𝓝 z, χ w = 0
  near_core : ∀ z ∈ S.core, ∀ᶠ w in 𝓝 z, χ w = 1
  middle : ∀ z ∈ S.middle, χ z = 1

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
