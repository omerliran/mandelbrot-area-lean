module

public import MandelbrotArea.HullEntryBasic

/-!
# A retained half-ball at a lifted foot
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {S : Layout Idx} {E : Passage S}
  {J : Set ℝ} {s : ℝ} {U : Set ℂ} {x : ℂ} {F G P : ℂ → ℂ} {n : ℕ}

public theorem Recovered.foot_ball (h : Recovered x n P (E.physical J) G F)
    (o : IsOpen J) (m : J ⊆ E.baseInterval) (j : s ∈ J)
    (u : U ∈ 𝓝 (E.foot G s)) :
    ∃ r > 0, ball (xy (s,0)) r ∩ band 1 ⊆ E.retained J ∧
      MapsTo (G ∘ E.start.chart) (ball (xy (s,0)) r ∩ band 1) U := by
  have c : (G ∘ E.start.chart) ⁻¹' U ∈ 𝓝[E.retained J] (xy (s,0)) :=
    h.box_cont _ (Passage.retained_floor (m j) J) u
  obtain ⟨V, op, v, sub⟩ := mem_nhdsWithin.mp c
  have a : Complex.re ⁻¹' J ∈ 𝓝 (xy (s,0)) :=
    (o.preimage Complex.continuous_re).mem_nhds (by rwa [mem_preimage, xy_re])
  obtain ⟨r, pos, b⟩ := Metric.mem_nhds_iff.mp (inter_mem (op.mem_nhds v) a)
  have inside : ball (xy (s,0)) r ∩ band 1 ⊆ E.retained J := by
    intro z hz
    have t : z.re ∈ J := (b hz.1).2
    exact ⟨⟨⟨hz.2.1.le, hz.2.2.le⟩, m t⟩, Or.inr t⟩
  exact ⟨r, pos, inside, fun _ hz => sub ⟨(b hz.1).1, inside hz⟩⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
