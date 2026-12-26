module

public import MandelbrotArea.RoundBoundBasic

/-!
# The round annulus lies between the island and the outer level
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {f : ℂ → ℂ} {K : Set ℂ} {h w R : ℝ}

public theorem roundTurn_inside (d : StripEnd f K w) (a : (0:ℂ) ∈ K)
    (b : ball (0:ℂ) R ⊆ filledStrip f K h) (p : 0 < R)
    (e₀ : Real.exp (2*π)*Metric.diam K ≤ R) :
    MapsTo (roundTurn R) (band 1) (f '' band h) := by
  intro z hz
  have pos : 0 < 2*π := by positivity
  have inside : roundTurn R z ∈ ball (0:ℂ) R := by
    rw [mem_ball, dist_zero_right, roundTurn_norm p]
    exact div_lt_self p (Real.one_lt_exp_iff.mpr (mul_pos pos hz.1))
  refine (b inside).resolve_left fun hit => ?_
  have bound := dist_le_diam_of_mem d.disk_compact.isBounded hit a
  rw [dist_zero_right, roundTurn_norm p] at bound
  have low := (le_div_iff₀' (Real.exp_pos _)).mpr e₀
  exact (div_lt_div_of_pos_left p (Real.exp_pos _)
    (Real.exp_lt_exp.mpr (mul_lt_of_lt_one_right pos hz.2))).not_ge (bound.trans low)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
