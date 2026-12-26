module

public import MandelbrotArea.BufferedLaneBasic

/-!
# Counting a family with bounded range and bounded fibers
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {ι : Type} {h b : ℕ}

public theorem range_fibers {α : Type} [Fintype ι] (f : ι → α)
    (p₀ : (Set.range f).ncard ≤ h)
    (p₁ : ∀ a ∈ Set.range f, {i | f i = a}.ncard ≤ b) :
    Fintype.card ι ≤ h*b := by
  have bound := pool_union (V := fun a => {i | f i = a}) (b₁ := b)
    (finite_range f) p₀ (fun a ha => ⟨Set.toFinite _, p₁ a ha⟩)
  rw [← Nat.card_eq_fintype_card, ← ncard_univ]
  refine (ncard_le_ncard ?_ bound.1).trans bound.2
  exact fun i _ => mem_iUnion₂.mpr ⟨f i, mem_range_self i, rfl⟩

public theorem count_injection {α β : Type} {V : Set α} {W : Set β}
    {f : α → β} (c : W.Finite) (p : W.ncard ≤ h) (q : MapsTo f V W) (j : InjOn f V) :
    V.ncard ≤ h :=
  (ncard_le_ncard_of_injOn f (fun _ hv => q hv) j c).trans p

end MandelbrotArea.Periods.Renorm.Coverage.Surface
