module

public import MandelbrotArea.OmitBandFrame
public import MandelbrotArea.OmitBandMeasure
public import MandelbrotArea.OmitBandDerivative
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
# Charging all lifts within one period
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

/-- The half-open frame sees all values of the open test, including
those achieved along a seam. -/
public theorem Layout.free_cover (h : ∀ l, StripMap (F l))
    (e : PermutesSheets F (S.width i)) (R : Set (Lane S × Bool)) :
    CoversStrip F (S.freeStrips i R) (S.freeFrame i R) := by
  intro l z m
  obtain ⟨n,d⟩ := Layout.frame_point m
  obtain ⟨j,v⟩ := e l n
  have p := S.free_sub i R m
  exact ⟨j,_,d,v z p,(stripWeight_shift p (h j) v).le⟩

public theorem Layout.free_cost [Fintype Λ] (h : ∀ l, StripMap (F l))
    (e : PermutesSheets F (S.width i)) (c : Differentiable ℂ Q)
    (v : ∀ l z, z ∈ band 1 → Q (F l z) = (S.side i).chart z) (R : Set (Lane S × Bool)) :
    ∃ V, StripCost V ((Fintype.card Λ:ℝ) * volume.real (S.rest i R)) ∧
      ∀ l, StripTest (F l) (S.freeStrips i R) V := by
  have b := stripValues_bdd h (S.free_sub i R) (S.side i) c v
  obtain ⟨m,n,d⟩ := S.frame_volume i R
  have a := (Layout.free_cover h e R).cost h (S.free_open i R) (S.free_sub i R) b m
    (fun _ t => t.1) n
  rw [d] at a
  exact ⟨_,a,stripSup_test h (S.free_sub i R) b⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
