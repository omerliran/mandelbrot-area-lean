module

public import MandelbrotArea.StripFamilyBasic

/-!
# Cost of a single strip chart on an open set of finite area
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {B : Layout Idx} {i : Idx} {x : ℂ} {n : ℕ}
  {F : ℂ → ℂ} {U₀ : Set ℂ}

public theorem OverStrip.cost (d : OverStrip B i x n F) (o : IsOpen U₀)
    (k : U₀ ⊆ band 1) (m₀ : volume U₀ ≠ ⊤) :
    ∃ ρ, StripCost ρ (volume.real U₀) ∧ ∀ z ∈ U₀, stripWeight F z ≤ ρ (F z) := by
  let Φ : Unit → ℂ → ℂ := fun _ => F
  have cover : CoversStrip Φ U₀ U₀ := fun j z hz => ⟨j, z, hz, rfl, le_rfl⟩
  have reg : ∀ j, StripMap (Φ j) := fun _ => d.map
  have c : Differentiable ℂ ((quad x)^[n]) :=
    fun z => (iterate_entire x n z (mem_univ _)).differentiableAt
  have b := stripValues_bdd reg k (B.side i) c (fun _ => d.over)
  refine ⟨stripSup Φ U₀, ?_, fun _ hz => stripWeight_le_sup b () hz⟩
  simpa only [Fintype.card_unit, Nat.cast_one, one_mul] using
    cover.cost reg o k b o.measurableSet k m₀

end MandelbrotArea.Periods.Renorm.Coverage.Surface
