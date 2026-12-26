module

public import MandelbrotArea.TipTraceMain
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
# Simultaneous alignment of a pair of sides and the physical sheet
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S : Layout Idx} {i k : Idx} {X Y : Side S} {r : ℝ}
  {m j : ℕ} {x y z a b : ℂ} {P : ℂ ≃ₜ ℂ} {G Q R : ℂ → ℂ}
  {M U V : Set ℂ} {γ η ρ τ ξ : C(I,ℂ)}
  {X' Y' : Side S} {s : ℝ} {g T : ℂ → ℂ}
  {v w χ : C(I,ℂ)} {F H : I × I → ℂ}

/-- The same target deck transformation matches the two ends and
identifies the physical projections on the entire open disk. -/
@[expose] public def SheetMatch (G R : ℂ → ℂ) (X Y X' Y' : Side S) : Prop :=
  ∃ g : ℂ → ℂ, ∃ d : ClosedDeck S.proj g,
    X'.move d = X ∧ Y'.move d = Y ∧ EqOn (G ∘ g) R disk

public theorem SheetMatch.ends (h : SheetMatch G R X Y X' Y') : SameEnds X Y X' Y' := by
  obtain ⟨g,d,l,t,_⟩ := h
  exact ⟨g,d,l,t⟩

/-- There is no residual stabilizer once a distinct ordered pair
has been fixed. -/
public theorem SheetMatch.rigid {E : Passage S}
    (h : SheetMatch G R E.start E.finish E.start E.finish) : EqOn G R disk := by
  obtain ⟨g,d,l,t,e⟩ := h
  have q := E.free d (Or.inl ⟨congrArg Side.arc l,congrArg Side.arc t⟩)
  intro z hz
  have a := e hz
  rwa [comp_apply,q (ball_subset_closedBall hz),id_eq] at a

public theorem PhysicalSheet.predeck (h : PhysicalSheet S Q G) (d : ClosedDeck S.proj g) :
    PhysicalSheet S Q (G ∘ g) :=
  ⟨h.cont.comp d.map.analytic.continuousOn d.map.bij.mapsTo,
   fun z hz => (h.over _ (d.map.bij.mapsTo hz)).trans (d.over z hz)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
