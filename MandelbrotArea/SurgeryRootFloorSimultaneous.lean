module

public import MandelbrotArea.SurgeryRootFloorCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Simultaneous bounds on inverse derivatives at independent points
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

/-- The sum of independent inverse costs is still controlled by
the inverse mass at c. The same prices work on the entire half disk. -/
public theorem simultaneous :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c : ℂ} {n : ℕ} {r : ℝ},
      c ∉ attracting → Clear c n r → ∃ b : ℕ → ℝ, 1 ≤ b 0 ∧
      (∀ i ≤ n, 0 < b i ∧ ∀ x ∈ ball c (r^2/2),
        1 < b i * ‖deriv ((quad c)^[i]) x‖) ∧
      ∑ i ∈ Finset.range (n+1), b i ≤ K*weights c n := by
  obtain ⟨A,a,H⟩ := uniform_total
  refine ⟨4*A,by linarith only [a],?_⟩
  intro c n r s h
  have p := sq_pos_of_pos h.pos
  let F := fun i ↦ (deriv ((quad c)^[i]))⁻¹
  let I := Finset.range (n+1)
  have E (i) (l : i ∈ I) (x) (X : x ∈ closedBall c (r^2)) :
      deriv ((quad c)^[i]) x ≠ 0 := by
    rw [(state c x i).2.deriv]
    apply unramified
    intro j J
    exact h.strict (J.trans_le (Nat.le_of_lt_succ (Finset.mem_range.mp l)))
      (by linarith only [mem_closedBall.mp X,p] : dist x c ≤ 1000*r^2)
  have G (i) (l : i ∈ I) : AnalyticOnNhd ℂ (F i) (closedBall c (r^2)) :=
    ((iterate_entire c i).deriv.mono (subset_univ _)).inv (E i l)
  have M (i) (l : i ∈ I) :
      ∃ w ∈ closedBall c (r^2/2), IsMaxOn (fun z ↦ ‖F i z‖) (closedBall c (r^2/2)) w :=
    (isCompact_closedBall _ _).exists_isMaxOn (nonempty_closedBall.mpr (half_pos p).le)
      ((G i l).continuousOn.norm.mono (closedBall_subset_closedBall (half_le_self p.le)))
  choose! u U W using M
  let b := fun i ↦ 2*‖F i (u i)‖
  have L (i) (l : i ∈ I) (x) (X : x ∈ closedBall c (r^2/2)) :
      2 ≤ b i*‖deriv ((quad c)^[i]) x‖ := by
    have V := norm_pos_iff.mpr (E i l x
      (closedBall_subset_closedBall (half_le_self p.le) X))
    unfold b
    rw [mul_assoc]
    apply le_mul_of_one_le_right (by norm_num)
    rw [← div_le_iff₀ V,one_div,← norm_inv]
    exact W i l X
  have Y (i) (l : i ≤ n) : 0 < b i ∧ ∀ x ∈ ball c (r^2/2),
      1 < b i * ‖deriv ((quad c)^[i]) x‖ := by
    have g : i ∈ I := Finset.mem_range.mpr (Nat.lt_succ_of_le l)
    exact ⟨pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num)
      (L i g c (mem_closedBall_self (half_pos p).le))) (norm_nonneg _),
      fun x X ↦ lt_of_lt_of_le (by norm_num) (L i g x (ball_subset_closedBall X))⟩
  refine ⟨b,?_,Y,?_⟩
  · have J := (Y 0 (Nat.zero_le _)).2 c (mem_ball_self (half_pos p))
    simpa only [iterate_zero,deriv_id,norm_one,mul_one] using J.le
  have V (z) (Z : z ∈ sphere c (r^2)) : ∑ i ∈ I, ‖F i z‖ ≤ A*weights c n := by
    simp only [F,Pi.inv_apply,norm_inv]
    exact H s h (mem_sphere.mp Z).le
  have Q := separate_values (u:=u) p G V (fun i l ↦ mem_closedBall.mp (U i l))
  unfold b
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left Q (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end
end MandelbrotArea.Periods.Surgery.RootFloor
