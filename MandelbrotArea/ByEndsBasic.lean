module

public import MandelbrotArea.LowTipsMain
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Path classes in the physical marked plane
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S B D : Layout Idx} {i j : Idx}
  {X Y X' Y' : Side S} {W Z : Side B} {A C : Side D} {r s ε : ℝ}
  {α : Idx → ℝ} {f g F : ℂ → ℂ} {γ η ρ τ ξ : C(I,ℂ)}

/-- A witness in the physical layout at a specified cutoff. -/
@[expose] public def AtSides (X Y : Side S) (r : ℝ) (τ : C(I,ℂ)) : Prop :=
  ∃ i j, X.atLabel i ∧ Y.atLabel j ∧ CapWitness S.marks (S.pool i r) (S.pool j r)
    (S.chart i 0) (S.chart j 0) S.proj X Y r τ

/-- Membership in the marked class specified by two lifted ends. -/
@[expose] public def ByEnds (X Y : Side S) (τ : C(I,ℂ)) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < 1/2 ∧ AtSides X Y r τ

public theorem AtSides.byEnds (h : AtSides X Y r τ) (p : 0 < r) (q : r < 1/2) :
    ByEnds X Y τ := ⟨r,p,q,h⟩

public theorem AtSides.horizontal (h : AtSides X Y r τ) : Horizontal S.marks τ := by
  obtain ⟨i,j,_,_,k⟩ := h
  exact k.horizontal ⟨i,rfl⟩ ⟨j,rfl⟩

public theorem ByEnds.horizontal (h : ByEnds X Y τ) : Horizontal S.marks τ := by
  obtain ⟨_,_,_,k⟩ := h
  exact k.horizontal

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
