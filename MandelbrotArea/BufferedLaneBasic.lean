module

public import MandelbrotArea.RailChartCompare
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
# Buffered positions in a fixed auxiliary cover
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

/-- One lifted lane and its chosen terminal. A point of interest can
lie on any intervening retained leaf, including one that never hits
the terminal. -/
public structure BufferedLane (A B : Layout Idx) (x : ℂ) (n : ℕ)
    (U : Set ℂ) (P : ℂ → ℂ) (h : ℕ) (T : Set ℂ) where
  E : Passage A
  G : ℂ → ℂ
  F : ℂ → ℂ
  base : Set ℝ
  label : Idx
  start : Set ℂ
  data : LiftedLane E B x n U P G F base label start
  target : T ∈ B.lifted P

@[expose] public def BufferedLane.visits (d : BufferedLane A B x n U P h T) :=
  d.E.prefixPool B P d.G (EarlyHit d.E B P d.G d.base h T)

/-- Open-time physical positions with a closed prefix avoiding the
target. Only the flanks need a short first visit. -/
@[expose] public def BufferedLane.patch (d : BufferedLane A B x n U P h T) :=
  {p | ∃ s ∈ d.base, s ∈ bufferedBase (d.E.earlyBase B P d.G d.base h T) ∧
    ∃ t ∈ Ioo (0:ℝ) 1, Disjoint (d.E.rise d.G s '' Icc 0 t) T ∧ d.E.leaf s t = p}

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
