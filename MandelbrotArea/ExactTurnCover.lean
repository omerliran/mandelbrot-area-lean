module

public import MandelbrotArea.ExactTurnBasic

/-!
# Integer translates of the lifted end cover a low band
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {S : Layout Idx} {i : Idx} {f g : ℂ → ℂ}
  {p r : ℝ} {n : ℤ}

public theorem EndMap.cover (d : EndMap S i f g p n) (h₁ : 0 < r) (h₀ : r < 1/2)
    (l : MapsTo g (band r) (band (1/2))) :
    ∃ t > 0, ∀ z ∈ band t, ∃ k, z ∈ slide (g '' band r) (S.width i) k := by
  obtain ⟨δ, pos, low⟩ := S.approaches i _ (d.source.domain h₁ h₀).1 subset_union_left
  refine ⟨min δ r, lt_min pos h₁, ?_⟩
  intro z hz
  have sub : band r ⊆ band 1 := band_thin (h₀.trans (half_lt_self one_pos)).le
  have a : z ∈ band r := band_thin (min_le_right _ _) hz
  have b : S.strip i z ∈ f '' band r :=
    (low (band_thin (min_le_left _ _) hz)).resolve_left ((S.stripEnd i).misses _ (sub a))
  obtain ⟨y, hy, eq⟩ := b
  obtain ⟨k, e⟩ := (S.fibers i (l hy) (band_thin h₀.le a)).mp
    ((d.over y (sub hy)).trans eq)
  exact ⟨k, y, hy, e⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
