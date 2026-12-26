module

public import MandelbrotArea.StripEndRatio
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# A uniform clearance radius from the period bound
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {S : Layout Idx} {i : Idx} {U V K L D : Set ℂ}
  {f g C : ℂ → ℂ} {h s t p r a b : ℝ} {x y z : ℂ} {N : ℕ}

/-- Clearance in the physical plane, measured against any subset
inside the chosen level. -/
public theorem StripEnd.ball_subset (d : StripEnd f K p)
    (v : 0 < r) (u : 2*r ≤ p) (a : r ≤ t) (b : t+r ≤ 1/2)
    (w : 3*p ≤ N*r) (m : y ∈ filledStrip f K t) (k : D ⊆ filledStrip f K t)
    (e : ∀ x : ℝ, y ∉ f '' ball (hline t x) r) :
    ball y (clearance N * Metric.diam D) ⊆ filledStrip f K t := by
  have t₀ := v.trans_le a
  have t₁ : t < 1/2 := by linarith
  apply boundary_dist (d.domain t₀ t₁).1 (d.bounded (by linarith)) k m
  rw [d.frontier_eq t₀ t₁]
  exact d.level_ratio v u a b w e

/-- For a point in the initial disk the only hypotheses concern
the height, the period and the integer chain length. -/
public theorem StripEnd.clearance_at (d : StripEnd f K p) (h : 0 < a)
    (b : a ≤ 1/2) (v : 4*(a*p) ≤ 1) (w : 3 ≤ N*a) (m : y ∈ K) :
    ball y (clearance N * Metric.diam K) ⊆ filledStrip f K (a*p) := by
  have a₀ := mul_pos h d.pos
  have a₁ : 2*(a*p) ≤ p := by nlinarith [mul_le_mul_of_nonneg_right b d.pos.le]
  have k : 3*p ≤ (N:ℝ)*(a*p) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right w d.pos.le
  apply d.ball_subset a₀ a₁ le_rfl (by linarith) k (.inl m) subset_union_left
  rintro x ⟨z,l,rfl⟩
  have q := StripEnd.ball_low (z := hline (a*p) x) (r := a*p)
    (by rw [hline_im]) (by rw [hline_im]; linarith)
  exact d.misses z (band_thin (by norm_num : (1:ℝ)/2 ≤ 1) (q l)) m

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
