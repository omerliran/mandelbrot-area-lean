module

public import MandelbrotArea.EdgePoissonHalf

/-!
# Odd reflection and the nonvanishing exponential correction
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {z : ℂ} {R : ℝ} {g u : ℂ → ℂ} {h₁ V₁ : ℂ → ℝ}

public theorem odd_regular (d : AnalyticOnNhd ℂ g (ball 0 R)) :
    AnalyticOnNhd ℂ (oddReal g) (ball 0 R) := by
  intro z i
  have j : conj z ∈ ball (0:ℂ) R := by
    rwa [mem_ball_zero_iff, Complex.norm_conj, ← mem_ball_zero_iff]
  exact (d z i).sub (d (conj z) j).conj_conj

public theorem odd_reflection (g : ℂ → ℂ) (z : ℂ) : conj (oddReal g (conj z)) = -oddReal g z := by
  rw [oddReal, oddReal, Complex.conj_conj, map_sub, Complex.conj_conj, neg_sub]

public theorem HalfData.correct_regular (a : HalfData R u h₁) (d : RealTrace R h₁ g V₁) :
    AnalyticOnNhd ℂ (corrected u g) (upperPart R) :=
  fun z i => (a.analytic z i).mul (odd_regular d.analytic z i.1).neg.cexp

public theorem HalfData.correct_ne (a : HalfData R u h₁) (g : ℂ → ℂ)
    (j : z ∈ upperPart R) : corrected u g z ≠ 0 := by
  have e : 0 < ‖u z‖ := (a.upper z (ball_subset_closedBall j.1) j.2) ▸ Real.exp_pos (h₁ z)
  exact mul_ne_zero (norm_pos_iff.mp e) (Complex.exp_ne_zero _)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
