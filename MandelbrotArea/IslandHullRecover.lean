module

public import MandelbrotArea.IslandHullBasic

/-!
# Recovering a relative neighborhood from a lifted chart
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {A B U V : Set ℂ} {F G g : ℂ → ℂ} {x z : ℂ}

public theorem Reached.lifted (d : Reached A g B x)
    (h : F z = g x) (c : ContinuousAt F z) (j : InjOn F U)
    (u : U ∈ 𝓝 z) (m : V ∈ 𝓝 x)
    (p : MapsTo G (V ∩ B) U) (e : EqOn (F ∘ G) g (V ∩ B)) :
    G '' (V ∩ B) ∈ 𝓝[F ⁻¹' A] z := by
  have r := d.covers V m
  rw [← h] at r
  obtain ⟨W, o, i, sub⟩ := mem_nhdsWithin.mp r
  have near : F ⁻¹' W ∈ 𝓝 z := c (o.mem_nhds i)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (inter_mem u near), self_mem_nhdsWithin]
    with w hw ha
  obtain ⟨y, hy, eq⟩ := sub ⟨hw.2, ha⟩
  exact ⟨y, hy, j (p hy) hw.1 ((e hy).trans eq)⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
