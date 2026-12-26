module

public import MandelbrotArea.StripAnchorMain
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
# Canonical terminal coordinates of a physical arc
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {P C G F : ℂ → ℂ} {U V W B K Y Z T : Set ℂ}
  {x y z : ℂ} {r R : ℝ} {t : I} {L : I → ℂ} {H : I × I → ℂ}
  {Idx : Type} {A S : Layout Idx} {i : Idx} {Γ : ℂ → ℂ} {δ ε : ℝ}
  {n : ℕ} {a b : I} {φ : I → ℂ}
  {X D : Side S} {Q g : ℂ → ℂ} {η : C(I,ℂ)} {v : I → ℂ} {k : ℤ}

/-- Ordinary strip coordinates for an open physical gap. The terminal
end is on the lower edge. Horizontal coordinates need not have limits. -/
public structure StripArc (S : Layout Idx) (i : Idx) (Q : ℂ → ℂ)
    (η : C(I,ℂ)) (φ : I → ℂ) : Prop where
  cont : ContinuousOn φ (Ioo 0 1)
  into : MapsTo φ (Ioo 0 1) (band 1)
  projects : EqOn (S.strip i ∘ φ) (Q ∘ η) (Ioo 0 1)
  finish : ∀ δ > 0, ∀ᶠ t in 𝓝[<] (1:I), φ t ∈ band δ

@[expose] public def LowDeparture (φ : I → ℂ) :=
  ∀ δ > 0, ∀ᶠ t in 𝓝[>] (0:I), φ t ∈ band δ

@[expose] public def HighDeparture (φ : I → ℂ) :=
  ∀ δ < 1, ∀ᶠ t in 𝓝[>] (0:I), δ < (φ t).im

@[expose] public def shiftArc (φ : I → ℂ) (k : ℤ) (p : ℝ) :=
  fun t => φ t + (k:ℂ)*(p:ℂ)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
