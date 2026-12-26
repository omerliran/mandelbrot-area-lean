module

public import MandelbrotArea.HalfCylinderMatch
public import MandelbrotArea.HalfCylinderWindow
public import MandelbrotArea.HalfCylinderOpen
public import MandelbrotArea.HalfCylinderInt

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
# Half-open period windows project bijectively to the lower half-cylinders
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

/-- A full half-open period suffices at every height below one. -/
public theorem Circuit.window_image (d : Circuit P u ε L₀ R₀ k g)
    (a : Bank ε u) (p₀ : Projection U P) (t₀ : η ≤ 1) :
    projectStrip P L₀ R₀ '' window (stride k) η = projectStrip P L₀ R₀ '' band η := by
  apply Subset.antisymm (image_mono (fun _ h => h.1))
  rintro _ ⟨x,l₀,rfl⟩
  obtain ⟨n,h⟩ := in_window (d.positive a) l₀
  exact ⟨_,h,d.project_int p₀ (band_thin t₀ l₀) n⟩

/-- On the entire lower half of a strip, the physical equivalence
relation is precisely translation by the period. -/
public theorem Collars.fibers (s₀ : Collars U 𝒞 Rₛ eₛ)
    (p₀ : Projection U P) (o : IsOpen U) (a : EndLift P (𝒞 i) (eₛ i) u)
    (d : Circuit P u (eₛ i) L₀ R₀ k g)
    (m : x ∈ band (1/2)) (n : y ∈ band (1/2)) :
    projectStrip P L₀ R₀ x = projectStrip P L₀ R₀ y ↔
    ∃ r₀ : ℤ, x = y + (r₀:ℂ)*(stride k:ℂ) := by
  have t₀ : (1:ℝ)/2 ≤ 1 := by norm_num
  have x₀ := band_thin t₀ m
  have y₀ := band_thin t₀ n
  constructor
  · intro q₀
    obtain ⟨h₁,w₀,l₀⟩ := d.ordered.exchange d.ordered.toEnds p₀ o y₀ x₀ q₀
    have v₀ := d.ordered.to_disk y₀
    have b₀ := (s₀.positive_match p₀ o a a d.ordered d.ordered w₀ v₀
      (d.ordered.low_pos n) (by rw [l₀]; exact d.ordered.low_pos m)).2
    obtain ⟨r₀,t₁⟩ := d.action_int p₀ a (s₀.port i) w₀ b₀
    have t₂ := t₁ _ v₀
    rw [l₀,d.ordered.inverse.2 x₀,d.ordered.inverse.2 y₀] at t₂
    exact ⟨r₀,t₂⟩
  rintro ⟨r₀,rfl⟩
  exact d.project_int p₀ y₀ r₀

public theorem Collars.window_inj (s₀ : Collars U 𝒞 Rₛ eₛ)
    (p₀ : Projection U P) (o : IsOpen U) (a : EndLift P (𝒞 i) (eₛ i) u)
    (d : Circuit P u (eₛ i) L₀ R₀ k g) :
    InjOn (projectStrip P L₀ R₀) (window (stride k) (1/2)) := by
  intro x m y n q₀
  obtain ⟨r₀,h⟩ := (s₀.fibers p₀ o a d m.1 n.1).mp q₀
  exact window_unique (d.positive a.toBank) m n r₀ h

public theorem Collars.window_bij (s₀ : Collars U 𝒞 Rₛ eₛ)
    (p₀ : Projection U P) (o : IsOpen U) (a : EndLift P (𝒞 i) (eₛ i) u)
    (d : Circuit P u (eₛ i) L₀ R₀ k g) :
    BijOn (projectStrip P L₀ R₀) (window (stride k) (1/2)) (funnel P L₀ R₀) := by
  have e : projectStrip P L₀ R₀ '' window (stride k) (1/2) = funnel P L₀ R₀ :=
    d.window_image a.toBank p₀ (by norm_num)
  rw [← e]
  exact (s₀.window_inj p₀ o a d).bijOn_image

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
