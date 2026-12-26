module

public import MandelbrotArea.PerturbNormal
import MandelbrotArea.StationaryChart
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Limits of uniformly bounded analytic maps on a disk
-/

open Set Filter Function Metric

namespace MandelbrotArea.Periods.Stationary
noncomputable section

/-- Both the maps and their derivatives converge locally uniformly along
the prescribed ultrafilter, with no further choice of a subsequence. -/
public theorem normal {ι : Type} {F : ι → ℂ → ℂ} {R B : ℝ}
    (L : Ultrafilter ι) (pos : 0 < R)
    (a : ∀ i, AnalyticOnNhd ℂ (F i) (ball 0 R))
    (b : ∀ i, ∀ z ∈ ball (0:ℂ) R, ‖F i z‖ ≤ B) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (ball 0 R) ∧
      TendstoLocallyUniformlyOn F f (L : Filter ι) (ball 0 R) ∧
      TendstoLocallyUniformlyOn (deriv ∘ F) (deriv f) (L : Filter ι) (ball 0 R) := by
  have out : MapsTo (chart 0 R) (ball 0 1) (ball 0 R) := by
    intro z hz
    rw [mem_ball,chart_center _ _ pos]
    exact mul_lt_of_lt_one_right pos (mem_ball_zero_iff.mp hz)
  have back : MapsTo (coord 0 R) (ball 0 R) (ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff,coord_norm _ _ pos,div_lt_one pos]
    exact hz
  let Y := fun i ↦ F i ∘ chart 0 R
  have u : ∀ i, AnalyticOnNhd ℂ (Y i) (ball 0 1) :=
    fun i ↦ (a i).comp (fun z _ ↦ chart_analytic _ _ z) out
  have bound : ∀ i z, ‖z‖ < 1 → ‖Y i z‖ ≤ B :=
    fun i _ hz ↦ b i _ (out (mem_ball_zero_iff.mpr hz))
  obtain ⟨f,an,lim⟩ := Perturbation.bounded_family L u bound
  have t := Perturbation.uniform_limit u bound lim
  have inv : AnalyticOnNhd ℂ (coord 0 R) (ball 0 R) := fun z _ ↦ coord_analytic _ _ z
  have v : TendstoLocallyUniformlyOn F (f ∘ coord 0 R) (L : Filter ι) (ball 0 R) := by
    refine (t.comp _ back inv.continuousOn).congr ?_
    intro i z _
    simp only [Y,comp_apply,chart_coord _ _ pos]
  exact ⟨_,an.comp inv back,v,v.deriv (Eventually.of_forall fun i ↦ (a i).differentiableOn)
    isOpen_ball⟩

end
end MandelbrotArea.Periods.Stationary
