module

public import MandelbrotArea.StripFamilyMain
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
# Integrating the multiplicity of active sheets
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
  {R ε : ℝ} {c₀ : List C(I,ℂ) × Set ℂ}
  {h : ℕ} {L : ℝ → ℂ}
  {p q : ℂ} {ω : List C(I,ℂ)} {V H R₀ : Set ℝ}
  {cL : ContinuousOn L (Icc 0 1)}
  {cE : ContinuousOn (E.leaf s) (Icc 0 1)}
  {Z₀ : Set ℂ} {𝒱 : Set (Set ℂ)}
  {θ₁ : Set ℂ → ℝ}
  {w : ℂ} {ι : Type} {m : ℕ}
  {Γ : ℂ → ℂ} {j : Idx} {ζ : I → ℂ}
  {F₁ : ℂ → ℂ}
  {Φ : ι → ℂ → ℂ} {ρ : ℂ → ℝ} {U₀ : Set ℂ}
  {c : ℕ} {Ω : ι → Set ℂ}
variable [Fintype ι]

/-- Sum of the indicators, allowing arbitrary finite families of
open sets. -/
@[expose] public def sheetCount (Ω : ι → Set ℂ) (z : ℂ) :=
  ∑ j, (Ω j).indicator (fun _ => (1 : ℝ)) z

/-- Domination on all active sheets of one strip, regardless of how
many inverse branches the underlying iterate has globally. -/
@[expose] public def AnchoredBand.pays (g : AnchoredBand B i x n P R)
    (A : Layout Idx) (h : ℕ) (ρ : ℂ → ℝ) :=
  ∀ F, OverStrip B i x n F → ∀ z ∈ g.active A h F, stripWeight F z ≤ ρ (F z)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
