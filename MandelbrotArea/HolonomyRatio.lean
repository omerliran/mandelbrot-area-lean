module

public import MandelbrotArea.HolonomyWeights
public import MandelbrotArea.CutArea
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Ray.Analytic.Log

/-!
# A uniform comparison for triples of moving points
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

variable {c x y z w a b : ℂ} {r R B ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {h : ℂ → ℂ → ℂ} {ι : Type}

/-- A single bound for initially bounded ratios of two distances
with a common endpoint. -/
@[expose] public def ratioCost : ℝ := max 1 (Renorm.Visits.Punctures.cost 2 8)

public lemma ratioCost_ge : 1 ≤ ratioCost := le_max_left _ _
public lemma ratioCost_pos : 0 < ratioCost := lt_of_lt_of_le zero_lt_one ratioCost_ge

/-- Schottky comparison for triples of labels of a holomorphic motion.
There is no spatial regularity assumption on the set of labels. -/
public lemma HolomorphicMotion.ratio (d : HolomorphicMotion c R X h)
    (p : x ∈ X) (q : y ∈ X) (u : z ∈ X)
    (m : dist x y ≤ 8*dist x z) (v : a ∈ closedBall c (R/2)) :
    dist (h a x) (h a y) ≤ ratioCost * dist (h a x) (h a z) := by
  have l := ratioCost_pos
  by_cases e : x = y
  · rw [e,dist_self]
    positivity
  by_cases b : x = z
  · rw [← b,dist_self,mul_zero] at m
    exact ((dist_pos.mpr e).not_ge m).elim
  by_cases j : y = z
  · rw [j]
    exact le_mul_of_one_le_left dist_nonneg ratioCost_ge
  let f := fun t ↦ (h t x - h t y)/(h t x - h t z)
  have A (t) (w : t ∈ ball c R) : h t x-h t z ≠ 0 :=
    sub_ne_zero.mpr (fun r ↦ b (d.inj t w p u r))
  have g : AnalyticOnNhd ℂ f (ball c R) := fun t w ↦
    ((d.analytic x p t w).sub (d.analytic y q t w)).div
      ((d.analytic x p t w).sub (d.analytic z u t w)) (A t w)
  have k (t) (w : t ∈ ball c R) : f t ≠ 0 ∧ f t ≠ 1 := by
    refine ⟨div_ne_zero (sub_ne_zero.mpr (fun r ↦ e (d.inj t w p q r))) (A t w),fun r ↦ ?_⟩
    exact j (d.inj t w q u (sub_right_inj.mp ((div_eq_one_iff_eq (A t w)).mp r)))
  have t : ‖f c-0‖ ≤ 8*‖(1:ℂ)-0‖ := by
    rw [sub_zero,sub_zero,norm_one,mul_one]
    unfold f
    rw [d.base _ p,d.base _ q,d.base _ u,norm_div,← dist_eq_norm,← dist_eq_norm,
      div_le_iff₀ (dist_pos.mpr b)]
    exact m
  have z₀ := half_pos d.R_pos
  have D : 2*(R/2) = R := by ring
  have w := Surgery.FlightPressure.Chart.Plane.two z₀ zero_ne_one
    (c:=c) (f:=f) (by rwa [D]) (by rw [D]; exact k)
    (mem_closedBall_self z₀.le) v (by norm_num) t
  rw [sub_zero,sub_zero,norm_one,mul_one] at w
  have W := w.trans (show Renorm.Visits.Punctures.cost 2 8 ≤ ratioCost from le_max_right _ _)
  have V := closedBall_subset_ball (half_lt_self d.R_pos) v
  rw [dist_eq_norm,dist_eq_norm]
  exact (div_le_iff₀ (norm_pos_iff.mpr (A a V))).mp (by simpa only [f,norm_div] using W)

/-- A finite packing bound in a set of finite area. Radii may be zero. -/
public lemma packing_bound (s : Finset ι) (x : ι → ℂ) (r : ι → ℝ)
    (p : ∀ i, 0 ≤ r i) (v : ∀ i, ball (x i) (r i) ⊆ U) (u : volume U ≠ ⊤)
    (m : ∀ i j, i ≠ j → r i + r j ≤ dist (x i) (x j)) :
    (∑ i ∈ s, (r i)^2) * π ≤ volume.real U := by
  have j : (s : Set ι).PairwiseDisjoint (fun i ↦ ball (x i) (r i)) :=
    fun i _ k _ e ↦ ball_disjoint_ball (m i k e)
  have eq := measureReal_biUnion_finset (μ:=volume) j (fun _ _ ↦ measurableSet_ball)
    (fun _ _ ↦ measure_ball_lt_top.ne)
  rw [Finset.sum_mul]
  simp only [Univalent.Cut.ball_area _ (p _)] at eq
  rw [← eq]
  exact measureReal_mono (iUnion₂_subset (fun i _ ↦ v i)) u

end
end MandelbrotArea.Periods.Parapuzzle
