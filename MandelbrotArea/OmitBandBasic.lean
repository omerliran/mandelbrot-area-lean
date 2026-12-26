module

public import MandelbrotArea.LeafMassMain
public import MandelbrotArea.SheetCountMain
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
# Testing departures outside a prescribed list
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open scoped ENNReal
variable {Λ : Type} {Idx : Type} {S : Layout Idx} {E : Passage S} {X : Side S}
  {G H : ℂ → ℂ} {V W : ℂ → ℝ} {L : ℝ → ℂ}
  {A D : Set ℂ} {J K : Set ℝ} {a b s t k r : ℝ} {n : ℕ} {z : ℂ}
  {i : Idx} {R : Set (Lane S × Bool)} {F : Λ → ℂ → ℂ} {Q : ℂ → ℂ} {a₀ : ℂ}

/-- Either orientation may be selected independently. -/
@[expose] public def Passage.avoids (E : Passage S) (R : Set (Lane S × Bool)) :=
  ∀ k ∈ R, ¬ E.related (Lane.station k).route

/-- Open set used for testing. No cut is made at a period seam. -/
@[expose] public def Layout.freeStrips (S : Layout Idx) (i : Idx) (R : Set (Lane S × Bool)) :=
  {z : ℂ | ∃ E : Passage S, E.start = S.side i ∧ E.avoids R ∧ z ∈ E.testBand}

/-- Coordinates remaining after removing the prescribed open middles. -/
@[expose] public def Layout.rest (S : Layout Idx) (i : Idx) (R : Set (Lane S × Bool)) :=
  S.frame i (S.seam i) \ ⋃ k : ↥R, (Lane.station k.val).piece i

/-- Only this part of one period needs to be charged. -/
@[expose] public def Layout.freeFrame (S : Layout Idx) (i : Idx) (R : Set (Lane S × Bool)) :=
  {z : ℂ | z ∈ band 1 ∧ z.re ∈ S.rest i R}

/-- Translation by one or more periods may permute the physical sheets. -/
@[expose] public def PermutesSheets (F : Λ → ℂ → ℂ) (w : ℝ) :=
  ∀ (l : Λ) (n : ℤ), ∃ k : Λ, ∀ z ∈ band 1, F k (z + ((n:ℝ)*w:ℝ)) = F l z

public theorem Layout.free_open (S : Layout Idx) (i : Idx) (R : Set (Lane S × Bool)) :
    IsOpen (S.freeStrips i R) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨E,h,p,m⟩
  exact ⟨_,fun _ u => ⟨E,h,p,u⟩,E.test_open,m⟩

public theorem Layout.free_sub (S : Layout Idx) (i : Idx) (R : Set (Lane S × Bool)) :
    S.freeStrips i R ⊆ band 1 := by
  rintro _ ⟨_,_,_,m⟩
  exact m.1

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
