module

public import MandelbrotArea.AnchoredBandBasic

/-!
# The common terminal of sheets active at a strip coordinate
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx ι : Type} {A B : Layout Idx} {P : ℂ → ℂ} {T Y : Set ℂ}
  {x z : ℂ} {n h : ℕ} {i : Idx} {R : ℝ}

public theorem AnchoredBand.unique (g : AnchoredBand B i x n P R)
    (a₀ : g.eligible T) (b₀ : g.eligible Y) : T = Y := by
  obtain ⟨a,ha,rfl⟩ := a₀
  obtain ⟨b,hb,rfl⟩ := b₀
  exact islandAt_eq (g.room.attached g.proj (rawPost_finite x n) g.pos g.lift hb ha)

public theorem AnchoredBand.shared (g : AnchoredBand B i x n P R)
    {f₀ : ι → ℂ → ℂ} [Nonempty ι] (l : ∀ j, z ∈ g.active A h (f₀ j)) :
    ∃ T, g.eligible T ∧ ∀ j, ∃ d : BufferedLane A B x n (punctured (rawPost x n) R) P h T,
      f₀ j z ∈ d.patch ∧ d.G (f₀ j z) = g.Γ z := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  obtain ⟨T,hT,_⟩ := (l j₀).2.2
  refine ⟨T,hT,fun j => ?_⟩
  obtain ⟨Y,hY,w⟩ := (l j).2.2
  rw [g.unique hT hY]
  exact w

end MandelbrotArea.Periods.Renorm.Coverage.Surface
