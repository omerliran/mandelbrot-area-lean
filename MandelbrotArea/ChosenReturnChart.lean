module

public import MandelbrotArea.ChosenReturnBasic

/-!
# A centered squaring chart for the chosen return domain
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {m : ℕ} {x : ℂ} {V : Set ℂ} {H β : ℂ → ℂ}

public theorem ReturnInverse.chart (d : ReturnInverse x m V H)
    (b₀ : DiskMap β V) (p : β 0 = (quad x)^[m+1] 0) :
    ∃ α, DiskMap α (chosenSource x V H) ∧ α 0 = 0 ∧
      ∀ z ∈ disk, (quad x)^[m+1] (α z) = β (z^2) := by
  let g := fun z => H (β z) - x
  have reg : AnalyticOnNhd ℂ g disk := fun z hz =>
    ((d.reg _ (b₀.bij.mapsTo hz)).comp (b₀.analytic z hz)).sub analyticAt_const
  have inj : InjOn g disk := fun _ ha _ hb e =>
    d.inj.comp b₀.bij.injOn b₀.bij.mapsTo ha hb (sub_left_inj.mp e)
  obtain ⟨α, chart, center, sq⟩ := square_chart reg inj (by simp only [g, p, d.center, sub_self])
  have source : squarePre (g '' disk) = chosenSource x V H := by
    ext z
    constructor
    · rintro ⟨a, ha, e⟩
      exact ⟨β a, b₀.bij.mapsTo ha, sub_eq_iff_eq_add.mp e⟩
    · rintro ⟨y, hy, e⟩
      obtain ⟨a, ha, rfl⟩ := b₀.bij.surjOn hy
      exact ⟨a, ha, sub_eq_iff_eq_add.mpr e⟩
  rw [source] at chart
  refine ⟨α, chart, center, fun z hz => d.value (b₀.bij.mapsTo (disk_square hz)) ?_⟩
  exact eq_sub_iff_add_eq.mp (sq z hz)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
