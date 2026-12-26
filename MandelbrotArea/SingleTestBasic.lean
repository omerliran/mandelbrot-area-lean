module

public import MandelbrotArea.StripBudgetMain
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
# Physical area bounds for a common squared density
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

/-- An integrable nonnegative squared density with a physical area bound. -/
public structure StripCost (V : ℂ → ℝ) (r : ℝ) : Prop where
  nonneg : ∀ y, 0 ≤ V y
  measurable : Measurable V
  integrable : Integrable V
  bound : (∫ y, V y) ≤ r

public theorem StripCost.mono (h : StripCost V r) (e : r ≤ s) : StripCost V s :=
  ⟨h.nonneg,h.measurable,h.integrable,h.bound.trans e⟩

public theorem StripTest.increase (h : StripTest H A V) (e : V ≤ W) : StripTest H A W :=
  ⟨h.regular,fun z p => (h.major z p).trans (mul_le_mul_of_nonneg_right (e _) (sq_nonneg _))⟩

public theorem StripTest.restrict (h : StripTest H A V) (s : D ⊆ A) : StripTest H D V :=
  ⟨h.regular.mono s,fun z p => h.major z (s p)⟩

public theorem Tested.increase (h : Tested V L J) (e : V ≤ W) : Tested W L J := by
  obtain ⟨o,H,A,Z,p,q⟩ := h
  exact ⟨o,H,A,Z,p.increase e,q⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
