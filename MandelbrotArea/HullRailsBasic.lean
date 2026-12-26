module

public import MandelbrotArea.HullEntryMain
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
# Two stopped flanking paths and their common roof
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {Idx : Type} {S : Layout Idx} {E : Passage S}
  {J : Set ℝ} {a b r s t u v : ℝ} {U K B W D Y : Set ℂ} {x y z : ℂ}
  {F G P : ℂ → ℂ} {n : ℕ} {T M Z : Set ℂ}

/-- Two flanking leaves with stopping times on one connected roof.
Time zero belongs to the starting island and both terminal times
are positive, possibly equal to one. -/
public structure Flanks (E : Passage S) (G : ℂ → ℂ) (J : Set ℝ)
    (T : Set ℂ) (a b u v : ℝ) : Prop where
  lt : a < b
  left : a ∈ J
  right : b ∈ J
  first : u ∈ Ioc (0:ℝ) 1
  last : v ∈ Ioc (0:ℝ) 1
  roof : IsPathConnected T
  arriveLeft : E.rise G a u ∈ T
  arriveRight : E.rise G b v ∈ T

/-- The closed rails up to the two stops. -/
@[expose] public def Passage.rails (E : Passage S) (G : ℂ → ℂ) (a b u v : ℝ) :=
  E.rise G a '' Icc 0 u ∪ E.rise G b '' Icc 0 v

/-- The same rails with their terminal points removed. -/
@[expose] public def Passage.shortRails (E : Passage S) (G : ℂ → ℂ) (a b u v : ℝ) :=
  E.rise G a '' Ico 0 u ∪ E.rise G b '' Ico 0 v

public theorem Flanks.base (h : Flanks E G J T a b u v)
    (m : J ⊆ E.baseInterval) : Icc a b ⊆ E.baseInterval :=
  Icc_subset_Icc (m h.left).1 (m h.right).2

public theorem Flanks.cover (h : Flanks E G J T a b u v) :
    E.rails G a b u v ⊆ E.shortRails G a b u v ∪ T := by
  rintro _ (⟨t,i,rfl⟩|⟨t,i,rfl⟩)
  · rcases i.2.eq_or_lt with e|e
    · exact .inr (e.symm ▸ h.arriveLeft)
    exact .inl (.inl ⟨t,⟨i.1,e⟩,rfl⟩)
  rcases i.2.eq_or_lt with e|e
  · exact .inr (e.symm ▸ h.arriveRight)
  exact .inl (.inr ⟨t,⟨i.1,e⟩,rfl⟩)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
