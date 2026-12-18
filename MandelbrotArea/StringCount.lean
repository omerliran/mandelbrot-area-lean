module

public import MandelbrotArea.StringSeparation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Counting large derivatives in a region

The estimate applies on arbitrary subsets of the indices and does
not require disjointness of the univalent images.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm MandelbrotArea.Rigidity MandelbrotArea.Rigidity.Backward
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Moving
noncomputable section


variable {a c w z : ℂ} {n i j k : ℕ} {r R t A B K : ℝ}
  {G : ℕ → ℂ → ℂ} {s : ℕ → ℂ} {p : ℂ → ℂ}
  {I J : Finset ℕ}

open MeasureTheory

public lemma radii_area {X : ℕ → ℂ} {u : ℕ → ℝ} (a : 0 ≤ A)
    (p : ∀ i ∈ I, 0 ≤ u i)
    (b : ∀ i ∈ I, ‖X i‖ + u i ≤ A)
    (s : ∀ i ∈ I, ∀ j ∈ I, i < j → Disjoint (ball (X i) (u i)) (ball (X j) (u j))) :
    ∑ i ∈ I, u i ^ 2 ≤ A^2 := by
  let B i := ball (X i) (u i)
  have l : (⋃ i ∈ I, B i) ⊆ ball 0 A := by
    intro z v
    obtain ⟨i,t,e⟩ := mem_iUnion₂.mp v
    rw [mem_ball_zero_iff]
    have y : ‖z-X i‖ < u i := by simpa [B,mem_ball,dist_eq_norm] using e
    linarith [norm_sub_norm_le z (X i),b _ t]
  have d : (↑I : Set ℕ).PairwiseDisjoint B := by
    intro i v j w h
    exact (lt_or_gt_of_ne h).elim (s i v j w) (fun e ↦ (s j w i v e).symm)
  have v := measureReal_mono (μ:=volume) l measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset d (fun _ _ ↦ measurableSet_ball)
    (fun _ _ ↦ measure_ball_lt_top.ne),Univalent.Cut.ball_area _ a] at v
  apply (mul_le_mul_iff_left₀ Real.pi_pos).mp
  rw [Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum ?_) v
  exact fun i t ↦ (Univalent.Cut.ball_area _ (p _ t)).ge

namespace Separated

variable (d : Separated I G)
include d

public lemma count_sq (a : 0 < A) (b : ∀ i ∈ I, ‖G i 0‖ ≤ A)
    (p : 0 ≤ t) (l : ∀ i ∈ I, t ≤ scale G i) :
    I.card * t^2 ≤ (12*A)^2 := by
  have v := radii_area (I:=I) (X:=fun i ↦ G i 0) (u:=fun _ ↦ t/8)
    (show 0 ≤ 3*A/2 by positivity) (fun _ _ ↦ by positivity)
    (fun i h ↦ by linarith [d.bound h,b i h,l i h]) (by
      intro i h j m q
      apply Set.disjoint_left.mpr
      intro w e f
      simp only [mem_ball] at e f
      linarith [dist_triangle_left (G i 0) (G j 0) w,d.gap h m q,l i h])
  rw [Finset.sum_const,nsmul_eq_mul] at v
  linarith

public theorem count (a : 0 < A) (b : ∀ i ∈ I, ‖G i 0‖ ≤ A)
    (p : 0 ≤ t) (l : ∀ i ∈ I, t ≤ scale G i) :
    Real.sqrt I.card * t ≤ 12*A := by
  have v : (Real.sqrt I.card * t)^2 ≤ (12*A)^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact d.count_sq a b p l
  exact le_of_sq_le_sq v (by positivity)

end Separated

end
end MandelbrotArea.Rigidity.Moving
