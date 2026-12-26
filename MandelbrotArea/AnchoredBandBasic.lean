module

public import MandelbrotArea.BufferedPatchMain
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
# Activating inverse sheets at a given strip coordinate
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

/-- One fixed lift of the entire ordinary strip, with radial clipping
beyond the auxiliary radius. -/
public structure AnchoredBand (B : Layout Idx) (i : Idx)
    (x : ℂ) (n : ℕ) (P : ℂ → ℂ) (R : ℝ) where
  Γ : ℂ → ℂ
  r : ℝ
  ε : ℝ
  room : StripRoom B i (rawPost x n) R r ε
  pos : 0 < R
  proj : Projection (punctured (rawPost x n) R) P
  lift : Anchors B P i R Γ

/-- Terminals attached to the low band of this particular lift. -/
@[expose] public def AnchoredBand.eligible (a : AnchoredBand B i x n P R) (T : Set ℂ) :=
  ∃ y, AttachedAt B P i a.r a.ε a.Γ y ∧ T = islandAt P (B.island i) y

/-- A doubled period window open on both sides. -/
@[expose] public def Layout.testWindow (B : Layout Idx) (i : Idx) :=
  rowBand (Ioo (-(B.width i)) (B.width i))

/-- An ordinary strip sheet is used at this coordinate if some
buffered lane meets its auxiliary lift there before reaching an
attached terminal. -/
@[expose] public def AnchoredBand.active (a : AnchoredBand B i x n P R)
    (A : Layout Idx) (h : ℕ) (F : ℂ → ℂ) :=
  {z ∈ B.testWindow i | B.strip i z ∈ ball (0:ℂ) R ∧
    ∃ T, a.eligible T ∧
    ∃ d : BufferedLane A B x n (punctured (rawPost x n) R) P h T,
      F z ∈ d.patch ∧ d.G (F z) = a.Γ z}

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
