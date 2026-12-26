module

public import MandelbrotArea.ChosenReturnProper
public import MandelbrotArea.ChosenReturnChart
public import MandelbrotArea.ChosenReturnIdentify
public import MandelbrotArea.ChosenReturnFull
public import MandelbrotArea.ChosenReturnExist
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
# Proper degree two from the chosen inverse and compact inclusion
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {m n k u i j : ℕ} {x a z y : ℂ} {ψ φ : ℂ → ℂ}
  {δ h s : ℝ} {b : Sizes} {G : ℕ → ℂ → ℂ} {P : ℂ ≃ₜ ℂ}
  {S T : Layout (Fin (m+1))} {K U V D W : Set ℂ} {H F Q : ℂ → ℂ}
  {α β : ℂ → ℂ} {t : ℝ} {g : ℂ → ℂ}

public theorem ReturnPair.inverse (p : ReturnPair S x K h)
    (a : 0 < h) (l : h < 1/2) :
    ∃ H, ReturnInverse x m (S.pool 0 h) H := by
  have t₀ : (quad x)^[m+1] 0 ∈ S.island 0 := p.image ▸ mem_image_of_mem _ p.zero
  obtain ⟨β,b₀,q⟩ := (S.stripEnd 0).disk a l t₀
  exact returnInverse_exists b₀ q p.avoid

public theorem ReturnPair.sets (p : ReturnPair S x K h)
    (d : ReturnInverse x m (S.pool 0 h) H) :
    H '' S.island 0 = quad x '' K ∧ K ⊆ chosenSource x (S.pool 0 h) H ∧
      ∀ z ∈ chosenSource x (S.pool 0 h) H, (quad x)^[m+1] z ∈ S.island 0 → z ∈ K :=
  p.identify_set d (p.identify d)

/-- The chosen preimage supplies a proper return of degree two as
soon as its compact inclusion has been proved geometrically. -/
public theorem ReturnPair.quadratic (p : ReturnPair S x K h)
    (d : ReturnInverse x m (S.pool 0 h) H) (a : 0 < h) (l : h < 1/2)
    (u : IsCompact (closure (chosenSource x (S.pool 0 h) H)))
    (v : closure (chosenSource x (S.pool 0 h) H) ⊆ S.pool 0 h) :
    QuadraticLike (quad x)^[m+1] (chosenSource x (S.pool 0 h) H) (S.pool 0 h) := by
  have t₀ : (quad x)^[m+1] 0 ∈ S.island 0 := p.image ▸ mem_image_of_mem _ p.zero
  obtain ⟨β,b₀,q⟩ := (S.stripEnd 0).disk a l t₀
  obtain ⟨α,t₁,z,e⟩ := d.chart b₀ q
  have o : IsOpen (chosenSource x (S.pool 0 h) H) :=
    t₁.bij.image_eq ▸ t₁.openImage _ isOpen_ball Subset.rfl
  exact ⟨o,((S.stripEnd 0).domain a l).1,u,v,
    (iterate_entire _ _).mono (subset_univ _),d.maps,fun _ a b => d.proper a b,
    α,β,t₁,b₀,z,e⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
