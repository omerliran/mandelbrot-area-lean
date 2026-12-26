module

public import MandelbrotArea.AnchoredBandCount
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
# Finite sheet families on the ordinary strip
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

/-- A physical strip chart over one ordinary strip. Injectivity of
the chart on the whole strip is not required. -/
public structure OverStrip (B : Layout Idx) (i : Idx) (x : ℂ) (n : ℕ)
    (F : ℂ → ℂ) : Prop where
  map : StripMap F
  over : ∀ z ∈ band 1, (quad x)^[n] (F z) = B.strip i z

/-- Enumerate the finitely many raw roots at one disk coordinate.
Off-disk values of the chosen functions play no part in the index. -/
public structure SheetIndex (B : Layout Idx) (x : ℂ) (n : ℕ)
    (Φ : ι → ℂ → ℂ) : Prop where
  sheet : ∀ j, RawSheet x n B.proj (Φ j)
  unique : Injective (fun j => Φ j 0)
  full : ∀ y, (quad x)^[n] y = B.proj 0 → ∃ j, Φ j 0 = y

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
