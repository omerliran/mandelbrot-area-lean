module

public import MandelbrotArea.HoleLayoutBasic

/-!
# Connectedness of the annulus around a chart disk
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {D : Holes Idx} {r : ℝ}

public theorem Holes.Room.shell (h : D.Room r) (i : Idx) :
    IsConnected (D.enlarged i r \ D.hole i) := by
  let ε := Real.log r / (2*π)
  have p := mul_pos zero_lt_two Real.pi_pos
  have pos : 0 < ε := div_pos (Real.log_pos h.large) p
  have radius : Real.exp (2*π*ε) = r := by
    unfold ε
    rw [mul_div_cancel₀ _ p.ne',Real.exp_log (zero_lt_one.trans h.large)]
  have inside : MapsTo wind (band ε) (ball 0 r) :=
    fun _ j ↦ mem_ball_zero_iff.mpr ((wind_inside j).2.trans_eq radius)
  have sub : ball (0:ℂ) r ⊆ ball 0 (D.radius i) := ball_subset_ball (h.small i).le
  have eq : D.enlarged i r \ D.hole i = (D.chart i ∘ wind) '' band ε := by
    apply Subset.antisymm
    · rintro _ ⟨⟨z,j,rfl⟩,k⟩
      have lo : 1 < ‖z‖ := lt_of_not_ge fun m ↦ k ⟨z,mem_closedBall_zero_iff.mpr m,rfl⟩
      obtain ⟨x,m,rfl⟩ := wind_band lo ((mem_ball_zero_iff.mp j).trans_eq radius.symm)
      exact ⟨x,m,rfl⟩
    rintro _ ⟨x,j,rfl⟩
    refine ⟨⟨_,inside j,rfl⟩,?_⟩
    rintro ⟨z,m,e⟩
    have u := D.inj i (closedBall_subset_ball (D.extra i) m) (sub (inside j)) e
    exact (wind_inside j).1.not_ge (mem_closedBall_zero_iff.mp (u ▸ m))
  rw [eq]
  exact (band_connected pos).image _ (fun x j ↦
    ((D.analytic i _ (sub (inside j))).comp (wind_reg x)).continuousAt.continuousWithinAt)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
