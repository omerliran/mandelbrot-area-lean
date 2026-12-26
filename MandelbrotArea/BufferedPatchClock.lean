module

public import MandelbrotArea.BufferedPatchBasic

/-!
# Closed prefixes on a fixed compact time interval
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A B : Layout Idx} {P : ℂ → ℂ} {U T : Set ℂ}
  {x z : ℂ} {n h : ℕ} {D₀ : Set (ℂ × I)}

public theorem BufferedLane.avoid_iff (d : BufferedLane A B x n U P h T)
    (p₀ : z ∈ rowBand d.base) :
    Disjoint (d.E.rise d.G z.re '' Icc 0 z.im) T ↔
    ∀ u : I, (d.G ∘ d.E.start.chart) (railPrefix (z,u)) ∉ T := by
  have pos : 0 < z.im := p₀.1.1
  constructor
  · intro k u
    have m : u.val * z.im ∈ Icc 0 z.im :=
      ⟨mul_nonneg u.property.1 pos.le, mul_le_of_le_one_left pos.le u.property.2⟩
    exact disjoint_left.mp k (mem_image_of_mem (d.E.rise d.G z.re) m)
  intro k
  apply disjoint_left.mpr
  rintro _ ⟨t, m, rfl⟩
  have v := k ⟨t / z.im, div_nonneg m.1 pos.le, (div_le_one pos).mpr m.2⟩
  change d.E.rise d.G z.re (t / z.im * z.im) ∉ T at v
  rwa [div_mul_cancel₀ _ pos.ne'] at v

public theorem prefix_open (o : IsOpen D₀) :
    IsOpen {z : ℂ | ∀ u : I, (z,u) ∈ D₀} := by
  apply isOpen_iff_mem_nhds.mpr
  intro z h
  have sub : ({z} : Set ℂ) ×ˢ (univ : Set I) ⊆ D₀ := by
    rintro ⟨w, u⟩ ⟨e, _⟩
    change w = z at e
    subst w
    exact h u
  obtain ⟨V, W, v, _, a, b, m⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ o sub
  exact mem_of_superset (v.mem_nhds (a (mem_singleton z))) fun _ i u => m ⟨i, b (mem_univ u)⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
