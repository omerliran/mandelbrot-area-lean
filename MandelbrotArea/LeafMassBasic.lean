module

public import MandelbrotArea.SingleTestMain
public import MandelbrotArea.WideBandResult
public import MandelbrotArea.StripFluxBasic
public import MandelbrotArea.ColumnBudgetBasic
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
# From individual crossings to transverse leaf mass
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

/-- Physical vertical of the leaf rectangle. -/
@[expose] public def Passage.leaf (E : Passage S) (s t : ℝ) := E.start.chart (xy (s,t))

/-- The density pulled back by a holomorphic chart. -/
@[expose] public def areaPull (H : ℂ → ℂ) (V : ℂ → ℝ) (z : ℂ) :=
  ‖deriv H z‖ ^ 2 * V (H z)

/-- Total energy on the open vertical. Its value on nonintegrable
exceptional leaves will not be used. -/
@[expose] public def leafTotal (V : ℂ → ℝ) (L : ℝ → ℂ) :=
  ∫ t in Ioo (0:ℝ) 1, leafEnergy V L t

/-- No measurability of the choice of the tested intervals is assumed. -/
@[expose] public def TestCount (V : ℂ → ℝ) (L : ℝ → ℂ) (n : ℕ) : Prop :=
  ∃ D : Fin n → Set ℝ, (∀ i, D i ⊆ Ioo 0 1) ∧
    Pairwise (fun i j => Disjoint (D i) (D j)) ∧ ∀ i, Tested V L (D i)

public theorem TestCount.lower (h : TestCount V L n) (f : AnalyticOnNhd ℝ L (Ioo 0 1))
    (v : ∀ y, 0 ≤ V y) (i : IntegrableOn (leafEnergy V L) (Ioo 0 1)) :
    (n:ℝ)^2 ≤ leafTotal V L := by
  obtain ⟨D,l,q,p⟩ := h
  simpa only [Fintype.card_fin,leafTotal] using tested_energy D l q p f v i

public theorem leafTotal_nonneg (v : ∀ y, 0 ≤ V y) (L : ℝ → ℂ) :
    0 ≤ leafTotal V L := integral_nonneg (leafEnergy_nonneg v L)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
