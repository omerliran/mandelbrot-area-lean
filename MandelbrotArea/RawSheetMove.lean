module

public import MandelbrotArea.RawSheetBasic

/-!
# Moving the lift and its recovering sheet by a deck transformation
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x : ℂ} {P Q F : ℂ → ℂ} {n : ℕ} {X : Type} [TopologicalSpace X]
  {A : Set X} {f h : X → ℂ}

public theorem RawSheet.move (d : RawSheet x n P F) (b : Deck P Q) :
    RawSheet x n P (F ∘ invFunOn Q disk) :=
  ⟨d.analytic.comp b.inverse.map.analytic b.inverse.map.bij.mapsTo,
    fun z i => (d.over _ (b.inverse.map.bij.mapsTo i)).trans (b.inverse.over z i)⟩

public theorem LiftsOn.move (l : LiftsOn P A f h) (b : Deck P Q) :
    LiftsOn P A f (Q ∘ h) :=
  ⟨b.map.analytic.continuousOn.comp l.cont l.into, b.map.bij.mapsTo.comp l.into,
    fun z i => (b.over _ (l.into i)).trans (l.proj z i)⟩

public theorem LiftsOn.undo (l : LiftsOn P A f h) (b : Deck P Q) (F : ℂ → ℂ) :
    EqOn ((F ∘ invFunOn Q disk) ∘ (Q ∘ h)) (F ∘ h) A :=
  fun _ i => congrArg F (b.map.bij.invOn_invFunOn.1 (l.into i))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
