module

public import MandelbrotArea.HolonomyRatio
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
# Uniform area bounds for families of moving chords
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

variable {c x y z w a b : ℂ} {r R B ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {h : ℂ → ℂ → ℂ} {ι : Type}

/-- Bound the total squared size of chords at *every* parameter in
the inner half-disk by packing actual disjoint disks in the image. -/
public lemma BoundedHolomorphicMotion.chord_budget
    (d : BoundedHolomorphicMotion c R X B h)
    (x y : ι → ℂ) (r : ι → ℝ) (m : ∀ i, x i ∈ X) (n : ∀ i, y i ∈ X)
    (l : ∀ i, dist (x i) (y i) ≤ 4*r i) (q : ∀ i, 0 ≤ r i)
    (e : ∀ i j, i ≠ j → r i + r j ≤ dist (x i) (x j))
    (s : Finset ι) (v : a ∈ closedBall c (R/2)) :
    (∑ i ∈ s, ‖h a (x i) - h a (y i)‖^2) ≤ (2*ratioCost)^2*(2*B)^2 := by
  let D := fun i ↦ ‖h a (x i) - h a (y i)‖
  let ρ := fun i ↦ D i/(2*ratioCost)
  have j := ratioCost_pos
  have p := d.B_nonneg
  have w := closedBall_subset_ball (half_lt_self d.R_pos) v
  have f (i) : 0 ≤ ρ i := by unfold ρ D; positivity
  have L (i) : ρ i ≤ B := by
    apply (div_le_iff₀ (by positivity : 0 < 2*ratioCost)).mpr
    apply (norm_sub_le _ _).trans
    nlinarith only [d.bound a w _ (m i),d.bound a w _ (n i),p,ratioCost_ge]
  have g (i k) (u : i ≠ k) : ρ i ≤ dist (h a (x i)) (h a (x k))/2 := by
    have t : dist (x i) (y i) ≤ 8*dist (x i) (x k) := by
      linarith only [e i k u,l i,q i,q k]
    have r₀ := d.toHolomorphicMotion.ratio (m i) (n i) (m k) t v
    rw [dist_eq_norm] at r₀
    exact (div_le_iff₀ (by positivity : 0 < 2*ratioCost)).mpr (by
      unfold D; linarith only [r₀])
  have b (i) : ball (h a (x i)) (ρ i) ⊆ ball (0:ℂ) (2*B) := by
    intro z t
    rw [mem_ball]
    apply (dist_triangle z (h a (x i)) _).trans_lt
    rw [dist_zero_right]
    linarith only [L i,d.bound a w _ (m i),mem_ball.mp t]
  have u (i k) (t : i ≠ k) : ρ i + ρ k ≤ dist (h a (x i)) (h a (x k)) := by
    have D₀ := g k i t.symm
    rw [dist_comm] at D₀
    linarith only [D₀,g i k t]
  have k := packing_bound s (fun i ↦ h a (x i)) ρ f b measure_ball_lt_top.ne u
  rw [Univalent.Cut.ball_area _ (by positivity)] at k
  have b₀ := le_of_mul_le_mul_right k Real.pi_pos
  have m₀ : (∑ i ∈ s, D i^2) = (2*ratioCost)^2 * ∑ i ∈ s, ρ i^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold ρ
    field_simp
  exact m₀.trans_le (mul_le_mul_of_nonneg_left b₀ (sq_nonneg _))

/-- For disjoint source disks, the squared distances in the image are
small in total once the source area is sufficiently small. The bound
is independent of the number of disks. -/
public theorem BoundedHolomorphicMotion.chord_transfer
    (d : BoundedHolomorphicMotion c R X B h)
    (x y : ι → ℂ) (r : ι → ℝ) (m : ∀ i, x i ∈ X) (n : ∀ i, y i ∈ X)
    (l : ∀ i, dist (x i) (y i) ≤ 4*r i) (q : ∀ i, 0 ≤ r i)
    (e : ∀ i j, i ≠ j → r i + r j ≤ dist (x i) (x j))
    (b : ∀ i, ball (x i) (r i) ⊆ U) (o : volume U ≠ ⊤)
    (s : Finset ι) (v : a ∈ closedBall c (R/4)) (A : ℝ) :
    A * (∑ i ∈ s, ‖h a (x i) - h a (y i)‖^2) ≤
      2*((2*ratioCost)^2*(2*B)^2+1) + Real.exp A * (16 * (volume.real U / π)) := by
  let F := fun i z ↦ h z (x i)-h z (y i)
  have p := half_pos d.R_pos
  have t := ball_subset_ball (half_le_self d.R_pos.le) (x:=c)
  have b₀ (i) : AnalyticOnNhd ℂ (F i) (ball c (R/2)) :=
    ((d.analytic _ (m i)).sub (d.analytic _ (n i))).mono t
  have j (i) : (∀ z ∈ ball c (R/2), F i z ≠ 0) ∨ (∀ z ∈ ball c (R/2), F i z = 0) := by
    by_cases l₀ : x i = y i
    · exact Or.inr fun z _ ↦ sub_eq_zero.mpr (congrArg (h z) l₀)
    exact Or.inl fun z hz ↦ sub_ne_zero.mpr (fun g ↦ l₀ (d.inj z (t hz) (m i) (n i) g))
  have y₀ : a ∈ closedBall c (R/2/2) := by rw [show R/2/2 = R/4 by ring]; exact v
  refine (weight_transfer p y₀ s F b₀ j
    (fun z u ↦ d.chord_budget x y r m n l q e s (ball_subset_closedBall u)) A).trans ?_
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have k := (le_div_iff₀ Real.pi_pos).mpr (packing_bound s x r q b o e)
  apply le_trans _ (mul_le_mul_of_nonneg_left k (by norm_num : (0:ℝ) ≤ 16))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  unfold F
  rw [d.base _ (m i),d.base _ (n i),← dist_eq_norm]
  exact (pow_le_pow_left₀ dist_nonneg (l i) 2).trans_eq (by ring)

end
end MandelbrotArea.Periods.Parapuzzle
