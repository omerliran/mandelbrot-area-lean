module

public import MandelbrotArea.StripEndBasic

/-!
# Connected shells separating a chart disk from a closed set
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {K L : Set ℂ} {C : ℂ → ℂ}

public theorem ClosedChart.shell (d : ClosedChart C K) (a : IsClosed L) (b : Disjoint K L) :
    ∃ V, IsOpen V ∧ IsConnected V ∧ K ⊆ V ∧ IsConnected (V \ K) ∧ Disjoint V L := by
  obtain ⟨r,h,reg,inj,miss⟩ := d.grow a.isOpen_compl (fun _ j => disjoint_left.mp b j)
  have sub : closedBall (0:ℂ) 1 ⊆ ball 0 r := closedBall_subset_ball h
  have conn := (convex_ball (0:ℂ) r).isConnected (nonempty_ball.mpr (zero_lt_one.trans h))
  refine ⟨C '' ball 0 r,chart_open isOpen_ball reg inj,conn.image C reg.continuousOn,
    d.image ▸ image_mono sub,?_,disjoint_left.mpr ?_⟩
  · rw [← d.image,← inj.image_sdiff_subset sub]
    apply IsConnected.image _ C (reg.continuousOn.mono sdiff_subset)
    let ε := Real.log r / (2*π)
    have p := mul_pos zero_lt_two Real.pi_pos
    have pos : 0 < ε := div_pos (Real.log_pos h) p
    have radius : Real.exp (2*π*ε) = r := by
      unfold ε
      rw [mul_div_cancel₀ _ p.ne',Real.exp_log (zero_lt_one.trans h)]
    have eq : ball (0:ℂ) r \ closedBall 0 1 = wind '' band ε := by
      ext z
      rw [Set.mem_sdiff,mem_ball_zero_iff,mem_closedBall_zero_iff,not_le]
      constructor
      · exact fun j => wind_band j.2 (j.1.trans_eq radius.symm)
      rintro ⟨x,j,rfl⟩
      exact ⟨(wind_inside j).2.trans_eq radius,(wind_inside j).1⟩
    rw [eq]
    exact (band_connected pos).image wind (fun x _ => (wind_reg x).continuousAt.continuousWithinAt)
  · rintro _ ⟨x,j,rfl⟩
    exact miss j

end MandelbrotArea.Periods.Renorm.Coverage.Surface
