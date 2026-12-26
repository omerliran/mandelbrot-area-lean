module

public import MandelbrotArea.StartIslandMain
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
# The components visited up to first arrival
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

/-- The geometric data shared by an entire family of retained verticals. -/
public structure LiftedLane (E : Passage A) (B : Layout Idx)
    (x : ℂ) (n : ℕ) (U : Set ℂ) (P G F : ℂ → ℂ)
    (J : Set ℝ) (i : Idx) (Y : Set ℂ) : Prop where
  layout : PuncturedLayout B U P
  apart : Pairwise (fun i j => Disjoint (A.island i) (A.island j))
  recovers : Recovered x n P (E.physical J) G F
  good : IsOpen J
  sub : J ⊆ E.baseInterval
  start : StartIsland E B x n P G F i Y

/-- First arrival on a designated component, which may be a later
visit to the same projected disk. -/
public structure FirstOn (E : Passage A) (G : ℂ → ℂ) (J : Set ℝ)
    (T : Set ℂ) (s t : ℝ) : Prop where
  good : s ∈ J
  time : t ∈ Ioc (0:ℝ) 1
  stop : E.rise G s t ∈ T
  before : ∀ r ∈ Ico (0:ℝ) t, E.rise G s r ∉ T

/-- All lifted components met by a closed prefix. -/
@[expose] public def Passage.met (E : Passage A) (B : Layout Idx)
    (P G : ℂ → ℂ) (s t : ℝ) :=
  {Z ∈ B.lifted P | ∃ r ∈ Icc 0 t, E.rise G s r ∈ Z}

public theorem FirstOn.flanks (l : FirstOn E G J T α u)
    (r : FirstOn E G J T β v) (p : α < β) (e : T ∈ B.lifted P) :
    Flanks E G J T α β u v :=
  ⟨p,l.good,r.good,l.time,r.time,Layout.lifted_path e,l.stop,r.stop⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
