module

public import MandelbrotArea.SheetCountBasic

/-!
# Counting sheets by their values at a common point of the disk
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {X : Side S} {r : ℝ}
  {m j : ℕ} {x a : ℂ} {P : ℂ ≃ₜ ℂ} {γ : C(I,ℂ)}

public theorem sheetSet_eval (X : Side S) (r : ℝ) (a : ℂ) (w : ↥disk)
    (c : Cycles m x P) (e : S.marks = labels m x) (j : ℕ) :
    InjOn (fun f : ↥disk → ℂ => f w) (sheetSet (P ∘ quad x)^[j] X r a) := by
  rintro _ ⟨G,h,rfl⟩ _ ⟨R,k,rfl⟩ p
  have eq := PhysicalSheet.unique c e h.sheet k.sheet w.property p
  exact funext (fun z => eq z.property)

public theorem sheetSet_bound {w : ↥disk} (c : Cycles m x P) (e : S.marks = labels m x)
    (v : ∀ G, FromMark (P ∘ quad x)^[j] G X r a → G w ∈ tipValues x P j a γ) :
    (sheetSet (P ∘ quad x)^[j] X r a).Finite ∧
      (sheetSet (P ∘ quad x)^[j] X r a).ncard ≤ (tipValues x P j a γ).ncard := by
  have hit : MapsTo (fun f : ↥disk → ℂ => f w)
      (sheetSet (P ∘ quad x)^[j] X r a) (tipValues x P j a γ) := by
    rintro _ ⟨G,h,rfl⟩
    exact v G h
  have inj := sheetSet_eval X r a w c e j
  have fin := tipValues_finite x P j a γ
  exact ⟨Set.Finite.of_injOn hit inj fin,ncard_le_ncard_of_injOn _ (fun _ h => hit h) inj fin⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
