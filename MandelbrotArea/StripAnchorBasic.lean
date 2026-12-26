module

public import MandelbrotArea.LiftRetractionMain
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
# Anchoring the low part of an ordinary strip in the auxiliary cover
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

/-- One enlarged neighborhood for the entire bottom part of a strip. -/
public structure StripRoom (S : Layout Idx) (i : Idx) (V : Set ℂ)
    (R r δ : ℝ) : Prop where
  grown : Grown (S.chart i) (S.island i) V R r
  pos : 0 < δ
  narrow : δ ≤ 1
  low : MapsTo (S.strip i) (band δ) (S.chart i '' ball 0 r)

/-- The lift of the radially clipped strip. No periodicity is
required of the lift. -/
@[expose] public def Anchors (S : Layout Idx) (P : ℂ → ℂ) (i : Idx)
    (R : ℝ) (Γ : ℂ → ℂ) :=
  LiftsOn P (band 1) (radialCut R ∘ S.strip i) Γ

/-- A point above the closed disk can be joined over its enlargement
to some point of the lifted low band. -/
@[expose] public def AttachedAt (S : Layout Idx) (P : ℂ → ℂ) (i : Idx)
    (r δ : ℝ) (Γ : ℂ → ℂ) (x : ℂ) :=
  x ∈ overIsland P (S.island i) ∧
    ∃ z ∈ band δ, JoinedIn (overIsland P (S.chart i '' ball 0 r)) x (Γ z)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
