module

public import MandelbrotArea.ActiveMassMain
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Recovering lifted components after a deck transformation
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {Idx : Type} {A B : Layout Idx} {E : Passage A} {J : Set ℝ}
  {P F G Q : ℂ → ℂ} {U K T W M Z Y : Set ℂ} {D : ℂ → Set ℂ}
  {x y z a : ℂ} {n : ℕ} {i : Idx}
  {s t u v α β : ℝ}
  {b : ℕ} {r τ : ℝ}
  {χ C : ℂ → ℂ → ℂ} {f : DiskFrames M D χ}
  {R : ∀ a ∈ M, DiskRoof (D a) W} {c₀ : List C(I,ℂ) × Set ℂ}
  {h : ℕ} {L : ℝ → ℂ}
  {p q : ℂ} {ω : List C(I,ℂ)} {V H R₀ : Set ℝ}
  {cL : ContinuousOn L (Icc 0 1)}
  {cE : ContinuousOn (E.leaf s) (Icc 0 1)}
  {Z₀ : Set ℂ} {𝒱 : Set (Set ℂ)}
  {θ₁ : Set ℂ → ℝ}
  {w : ℂ} {ι : Type} {m : ℕ}

public theorem Deck.mem_image_on (d : Deck P Q) (y₀ : Y ⊆ disk) (k : z ∈ disk) :
    Q z ∈ Q '' Y ↔ z ∈ Y := by
  refine ⟨?_,fun j => mem_image_of_mem Q j⟩
  rintro ⟨a,h,e⟩
  exact d.map.bij.injOn (y₀ h) k e ▸ h

public theorem Deck.undo_set (d : Deck P Q) (g : Y ⊆ disk) :
    invFunOn Q disk '' (Q '' Y) = Y := by
  apply Subset.antisymm
  · rintro _ ⟨_,⟨z,j,rfl⟩,rfl⟩
    rwa [d.map.bij.invOn_invFunOn.1 (g j)]
  · intro z j
    exact ⟨_,mem_image_of_mem Q j,d.map.bij.invOn_invFunOn.1 (g j)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
