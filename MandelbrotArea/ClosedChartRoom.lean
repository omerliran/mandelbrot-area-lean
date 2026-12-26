module

public import MandelbrotArea.ClosedChartBasic

/-!
# Enlarging a closed chart inside an open set
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {U K : Set ℂ} {f g : ℂ → ℂ}

public theorem ClosedChart.grow (d : ClosedChart f K) (o : IsOpen U) (m : K ⊆ U) :
    ∃ r : ℝ, 1 < r ∧ AnalyticOnNhd ℂ f (ball 0 r) ∧ InjOn f (ball 0 r) ∧ MapsTo f (ball 0 r) U := by
  obtain ⟨R,l,a,b⟩ := d.extend
  have p := a.continuousOn.isOpen_inter_preimage isOpen_ball o
  obtain ⟨δ,h,t⟩ := (isCompact_closedBall (0:ℂ) 1).exists_thickening_subset_open p
    (fun _ i => ⟨closedBall_subset_ball l i,m (d.bij.mapsTo i)⟩)
  rw [thickening_closedBall h zero_le_one] at t
  have sub := t.trans inter_subset_left
  exact ⟨δ+1,lt_add_of_pos_left _ h,a.mono sub,b.mono sub,fun _ i => (t i).2⟩

public theorem ClosedChart.compose (d : ClosedChart f K) (o : IsOpen U) (m : K ⊆ U)
    (a : AnalyticOnNhd ℂ g U) (b : InjOn g U) : ClosedChart (g ∘ f) (g '' K) := by
  obtain ⟨r,l,reg,inj,sub⟩ := d.grow o m
  exact ⟨⟨r,l,a.comp reg sub,b.comp inj sub⟩,by rw [image_comp,d.image]⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
