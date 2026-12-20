module

public import MandelbrotArea.SurgeryRootFloorAccumulated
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
# Resuming the inverse comparison with small signed partial sums
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open ReturnJet.Reciprocal.Translation
variable {S T : ℝ} {b : ℕ → ℝ}

/-- Restart the inverse comparison after a prefix that may have
had arbitrarily large intermediate partial sums. -/
public theorem resume (p : 0 < R) (t : 0 < B) (d₀ : 0 < dist c a)
    (l₀ : m ≤ n) (o : (quad c)^[m] x = critical m a)
    (e₀ : ‖x-c-partialSum c (m+1)*(a-c)‖ ≤ B*dist c a)
    (s : ∀ i, m ≤ i → i ≤ n → ‖partialSum c (i+1)‖ ≤ B)
    (q : ∀ i, 0 < b i)
    (G : ∀ i, m < i → i ≤ n → ∀ z ∈ ball c (R/2),
      deriv ((quad c)^[i]) z ≠ 0 ∧ ‖(deriv ((quad c)^[i]) z)⁻¹‖ < B ∧
      ‖(deriv ((quad c)^[i]) z)⁻¹‖ < b i)
    (h : 5*(B*dist c a)*Real.exp
      (16*dist c a/R*(∑ i ∈ Finset.range (n+1), b i)) ≤ R/4) :
    ∃ w, (quad c)^[n] w = critical n a ∧ dist w c ≤ R/4 := by
  let X := B*dist c a
  let α := 16*dist c a/R
  let V (i : ℕ) := 5*X*Real.exp (α*(∑ j ∈ Finset.range (i+1), b j))
  have x₀ : 0 < X := mul_pos t d₀
  have l : 0 < α := by unfold α;positivity
  have Y (i : ℕ) : 0 < V i := mul_pos (by positivity) (Real.exp_pos _)
  change V n ≤ R/4 at h
  suffices P : ∀ i, m ≤ i → i ≤ n → ∃ w, (quad c)^[i] w = critical i a ∧
      ‖w-c-partialSum c (i+1)*(a-c)‖ + 4*X ≤ V i by
    obtain ⟨w,U,Q⟩ := P n l₀ le_rfl
    refine ⟨w,U,?_⟩
    have M := norm_sub_norm_le (w-c) (partialSum c (n+1)*(a-c))
    rw [norm_mul,← dist_eq_norm,← dist_eq_norm,dist_comm a c] at M
    unfold X at Q x₀
    linarith only [M,Q.trans h,x₀,mul_le_mul_of_nonneg_right (s _ l₀ le_rfl) d₀.le]
  intro i g
  induction i, g using Nat.le_induction with
  | base =>
    intro _
    refine ⟨x,o,?_⟩
    have F : 1 ≤ Real.exp (α*(∑ j ∈ Finset.range (m+1), b j)) :=
      Real.one_le_exp_iff.mpr (mul_nonneg l.le (Finset.sum_nonneg (fun j _ ↦ (q j).le)))
    apply le_trans _ (le_mul_of_one_le_right (show 0 ≤ 5*X by positivity) F)
    unfold X
    linarith only [e₀]
  | succ i g ih =>
    intro I
    have J := Nat.le_of_succ_le I
    obtain ⟨z,Z,Q⟩ := ih J
    have W : V i ≤ R/4 := by
      apply le_trans _ h
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ l.le)
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ J))
      exact fun j _ _ ↦ (q j).le
    have D : dist z c + 2*B*dist c a < V i := by
      have M := norm_sub_norm_le (z-c) (partialSum c (i+1)*(a-c))
      rw [norm_mul,← dist_eq_norm,← dist_eq_norm,dist_comm a c] at M
      unfold X at Q x₀
      linarith only [M,Q,x₀,mul_le_mul_of_nonneg_right (s _ g J) d₀.le]
    obtain ⟨w,U,P⟩ := linear_step p (Y i) W t (q _) (G _ (Nat.lt_succ_of_le g) I) Z D
    refine ⟨w,U,?_⟩
    rw [partialSum_step,show w-c-(partialSum c (i+1)+(dyn c (i+1))⁻¹)*(a-c) =
      (w-z-(dyn c (i+1))⁻¹*(a-c))+(z-c-partialSum c (i+1)*(a-c)) by ring]
    have H : V (i+1) = V i*Real.exp (α*b (i+1)) := by
      unfold V
      rw [Finset.sum_range_succ,mul_add,Real.exp_add,← mul_assoc]
    rw [H]
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Y i).le)
    apply (add_le_add_left (norm_add_le _ _) _).trans
    change ‖w-z-(dyn c (i+1))⁻¹*(a-c)‖ ≤ α*b (i+1)*V i at P
    linarith only [P,Q]

end
end MandelbrotArea.Periods.Surgery.RootFloor
