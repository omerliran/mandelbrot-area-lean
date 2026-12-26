module

public import MandelbrotArea.SingleTestCost
public import MandelbrotArea.SingleTestVolume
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

/-!
# One physical chart costs at most the span plus two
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
  {G H Q : ℂ → ℂ} {V : ℂ → ℝ} {F : Λ → ℂ → ℂ}
  {A D : Set ℂ} {J : Set ℝ} {a b s t k d : ℝ} {z y : ℂ}
  {r : ℝ} {W : ℂ → ℝ} {v : I → ℂ} {X' Y Y' : Side S} {g R : ℂ → ℂ}
  {ξ η τ : C(I,ℂ)} {L : ℝ → ℂ} {m j : ℕ} {x : ℂ} {P : ℂ ≃ₜ ℂ}

/-- One regular physical chart over a passage gives an integrable
test with no multiplicity loss in its integral. -/
public theorem Passage.single_test (E : Passage S)
    (h : StripMap H) (c : Differentiable ℂ Q)
    (e : ∀ z ∈ band 1, Q (H z) = E.start.chart z) :
    ∃ V, StripCost V (E.span + 2) ∧ StripTest H E.testBand V := by
  let F : Unit → ℂ → ℂ := fun _ => H
  have r : CoversStrip F E.testBand E.testBand := fun i z m => ⟨i,z,m,rfl,le_rfl⟩
  have s : E.testBand ⊆ band 1 := fun _ m => m.1
  have l : ∀ i, StripMap (F i) := fun _ => h
  have b := stripValues_bdd l s E.start c (fun _ => e)
  obtain ⟨m,n⟩ := E.test_volume
  have cost := r.cost l E.test_open s b E.test_open.measurableSet s m
  exact ⟨_,by simpa only [Fintype.card_unit,Nat.cast_one,one_mul,n] using cost,
    stripSup_test l s b ()⟩

public theorem Passage.physical_test (E : Passage S) (h : PhysicalSheet S Q G)
    (c : Differentiable ℂ Q) (a : AnalyticOnNhd ℂ G disk) (b : ∀ z ∈ disk, deriv G z ≠ 0) :
    ∃ V, StripCost V (E.span + 2) ∧ StripTest (G ∘ E.start.lift) E.testBand V := by
  refine E.single_test (E.start.physical_map a b) c ?_
  intro z m
  exact (h.over _ (E.start.into m)).trans (E.start.cover m).symm

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
