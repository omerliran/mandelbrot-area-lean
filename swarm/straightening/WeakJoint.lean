import Connect
import MandelbrotArea.WeakPullbackMain

open Set
open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Parapuzzle
open MandelbrotArea.Periods.Parapuzzle.Gluing

namespace MandelbrotArea.Periods.Parapuzzle.Rim

/-- Without pointwise coverage, every connected restriction has a
straightening with a positive uniform gap for *all* periodic points. -/
theorem gap_of_failure {c : ℂ} {n : ℕ} {U V : Set ℂ}
    (s : InfiniteReturns c) (b : ¬ Ample c) (p : 0 < n)
    (q : QuadraticLike ((quad c)^[n]) U V) (i : (0:ℂ) ∈ filled ((quad c)^[n]) U) :
    ∃ (w : ℂ) (h : ℂ ≃ₜ ℂ), Principal ((quad c)^[n]) U w h ∧ w ∈ M ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ z m, 0 < m → (quad w)^[m] z = z → 1+ε ≤ ‖mulAt w z m‖ := by
  obtain ⟨w,h,a⟩ := Gluing.realize q
  have v := a.critical.mpr i
  exact ⟨w,h,a,v,(a.chart v).uniform_gap p s v b⟩

#print axioms gap_of_failure
end MandelbrotArea.Periods.Parapuzzle.Rim
