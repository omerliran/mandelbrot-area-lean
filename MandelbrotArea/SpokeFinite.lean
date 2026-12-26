module

public import MandelbrotArea.SpokeBasic

/-!
# Each puncture spoils at most one rim tip
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {K Z : Set ℂ} {C : ℂ → ℂ}

public theorem spoiled_finite (s : Z.Finite) (h : C 0 ∉ Z)
    (u : ∀ z ∈ frontier K, ∀ w ∈ frontier K, ∀ x ∈ spoke C z, x ∈ spoke C w →
      x ≠ C 0 → z = w) :
    (spoiled C K Z).Finite := by
  have one (x : ℂ) (hx : x ∈ Z) : {z ∈ frontier K | x ∈ spoke C z}.Subsingleton := by
    intro z hz w hw
    exact u z hz.1 w hw.1 x hz.2 hw.2 (fun e => h (e ▸ hx))
  apply (s.biUnion (fun x hx => (one x hx).finite)).subset
  intro z hz
  obtain ⟨x, m, hx⟩ := not_disjoint_iff.mp hz.2
  exact mem_iUnion₂.mpr ⟨x, hx, hz.1, m⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
