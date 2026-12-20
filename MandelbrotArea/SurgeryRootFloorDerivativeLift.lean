module

public import MandelbrotArea.SurgeryRootFloorShortStep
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
# Accumulating the relative loss of the derivative
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

public lemma derivative_next (c x : ℂ) (i : ℕ) :
    ‖deriv ((quad c)^[i+1]) x‖ = 2 * ‖(quad c)^[i] x‖ * ‖deriv ((quad c)^[i]) x‖ := by
  rw [iterate_succ',deriv_comp _ (quad_deriv _ _).differentiableAt
    (state c x i).2.differentiableAt,(quad_deriv _ _).deriv,norm_mul,norm_mul,
    Complex.norm_two]

public lemma factor_loss {X Y Z : ℝ} (u : A ≤ 1/2) (t : 0 ≤ A)
    (v : 0 ≤ B) (x : 0 ≤ X) (z : 0 ≤ Z)
    (d : (1-A)*Y ≤ D) (e : (1-B)*Z ≤ X*Y) :
    (1-(A+B))*Z ≤ X*D := by
  linarith only [mul_le_mul_of_nonneg_left d x,
    mul_le_mul_of_nonneg_left e (show 0 ≤ 1-A by linarith only [u]),
    mul_nonneg (mul_nonneg t v) z]

variable {b : ℕ → ℝ}

/-- For a change of parameter the final point has a lift whose
derivative pays at most the sum of the one-step relative losses. -/
public theorem derivative_lift (p : 0 < R)
    (h : ∀ i ≤ n, 0 < b i ∧ ∀ z ∈ ball c (R/2),
      1 < b i * ‖deriv ((quad c)^[i]) z‖)
    (v : dist y c ≤ R/8)
    (u : 48*dist c a/R*(∑ i ∈ Finset.range (n+1), b i) ≤ 1/2) :
    ∃ w, (quad c)^[n] w = (quad a)^[n] y ∧
      dist w c ≤ dist y c + 2*(∑ i ∈ Finset.range (n+1), b i)*dist c a ∧
      (1-48*dist c a/R*(∑ i ∈ Finset.range (n+1), b i))*‖deriv ((quad c)^[n]) w‖ ≤
        ‖deriv ((quad a)^[n]) y‖ := by
  induction n with
  | zero =>
    refine ⟨y,rfl,?_,?_⟩
    · have t := (h 0 le_rfl).1
      rw [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
      exact le_add_of_nonneg_right (by positivity)
    rw [(state c y 0).2.deriv,(state a y 0).2.deriv,Finset.sum_range_succ,
      Finset.sum_range_zero,zero_add]
    change (1-48*dist c a/R*b 0)*‖(1:ℂ)‖ ≤ ‖(1:ℂ)‖
    rw [norm_one,mul_one,sub_le_self_iff]
    have t := (h 0 le_rfl).1
    positivity
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add (48*dist c a/R)] at u
    have U := h (n+1) le_rfl
    have S : 0 ≤ ∑ i ∈ Finset.range (n+1), b i := Finset.sum_nonneg fun i I ↦
      (h i (Finset.mem_range.mp I).le).1.le
    have r : 0 ≤ 48*dist c a/R := by positivity
    have T := mul_nonneg r S
    have L := mul_nonneg r U.1.le
    have H := (le_add_of_nonneg_right L).trans u
    obtain ⟨x,Y,D,E⟩ := ih (fun _ i ↦ h _ (Nat.le_succ_of_le i)) H
    have Q : dist x c ≤ R/4 := by
      rw [div_mul_eq_mul_div,div_le_iff₀ p] at H
      linarith only [H,p,v,D]
    have M : dist ((quad c)^[n+1] x) ((quad a)^[n+1] y) = dist c a := by
      rw [iterate_succ_apply',iterate_succ_apply',Y]
      simp only [quad,dist_add_left]
    obtain ⟨w,W,F,G⟩ := short_step p U.1 U.2 Q M ((le_add_of_nonneg_left T).trans u)
    refine ⟨w,W,?_,?_⟩
    · rw [Finset.sum_range_succ]
      linarith only [F,D,dist_triangle w x c]
    rw [derivative_next c x,Y] at G
    rw [Finset.sum_range_succ,mul_add (48*dist c a/R),derivative_next a]
    exact factor_loss H T L (by positivity) (norm_nonneg _) E G

end
end MandelbrotArea.Periods.Surgery.RootFloor
