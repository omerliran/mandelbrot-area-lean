module

public import MandelbrotArea.HalfCylinderPole
public import MandelbrotArea.HalfCylinderCollision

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
# The entire stabilizer acts by the same period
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

/-- Preserving the arc makes the change of sheet a horizontal
translation of the entire open strip. -/
public theorem ClosedDeck.horiz (w₀ : ClosedDeck P g) (a : Bank ε u)
    (d : Oriented (shore u) L₀ R₀) (m : g '' shore u = shore u) :
    ∃ t : ℝ, ∀ z ∈ disk, channel L₀ R₀ (g z) = channel L₀ R₀ z + (t:ℂ) := by
  obtain ⟨b,h,q₀⟩ := d.pole
  obtain ⟨l₀,r₀⟩ := w₀.endpoints a a d d m h q₀
  obtain ⟨s₀,j,f₀⟩ := w₀.positive_factor d.toEnds
  rw [l₀,r₀] at f₀
  refine ⟨stride s₀,fun z i => ?_⟩
  have nz : target L₀ R₀ z ≠ 0 := fun e =>
    (d.up i).ne' (by rw [e,Complex.zero_im])
  rw [channel,channel,f₀ z (ball_subset_closedBall i) (d.ne_right i),level_scale j nz]

/-- The thin analytic collar suffices to determine the translation
at all heights. -/
public theorem Circuit.action_int (d : Circuit P u ε L₀ R₀ k g)
    (p₀ : Projection U P) (a : EndLift P C ε u) (c₀ : Port U C R ε)
    (w₀ : ClosedDeck P h) (e : h '' shore u = shore u) :
    ∃ n : ℤ, ∀ z ∈ disk, channel L₀ R₀ (h z) =
      channel L₀ R₀ z + (n:ℂ)*(stride k:ℂ) := by
  obtain ⟨t,f₀⟩ := w₀.horiz a.toBank d.ordered e
  obtain ⟨η,m,s₀,f⟩ := d.cylinder p₀ a c₀
  obtain ⟨x,j₀⟩ := (band_connected m).nonempty
  have i₀ := band_thin s₀ j₀
  have j₁ := (band_shift x t η).mpr j₀
  have i₁ := band_thin s₀ j₁
  have v₀ := d.ordered.to_disk i₀
  have v₁ := w₀.map.bij.mapsTo v₀
  have eq := f₀ _ v₀
  rw [d.ordered.inverse.2 i₀] at eq
  have y : projectStrip P L₀ R₀ (x + (t:ℂ)) = projectStrip P L₀ R₀ x := by
    rw [d.ordered.project p₀ i₁,d.ordered.project p₀ i₀,← eq,
      d.ordered.inverse.1 v₁,w₀.over _ v₀]
  obtain ⟨n,r₀⟩ := (f _ (.inl j₁) _ (.inl j₀)).mp y
  exact ⟨n,fun z i => (f₀ z i).trans (congrArg (channel L₀ R₀ z + ·) (add_left_cancel r₀))⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
