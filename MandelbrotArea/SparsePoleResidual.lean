module

public import MandelbrotArea.SparsePoleWindow
import Mathlib.Tactic.TFAE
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
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A two-part error bound for the finite pole transform
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace SparsePole
variable {c x y z w : ℂ} {n i j k l m q p : ℕ} {R B A δ ε C L K d s : ℝ}
  {f F : ℂ → ℂ} {V H : ↑components}

open Finset (range)
open Pushforward Pushforward.Rings Renorm.Recurrence
variable {v : ℕ → ℂ} {a t r u : ℝ} {b : ℕ} {I : Finset ℕ}

public lemma tail_mass (c : ℂ) (n : ℕ) :
    ∑ j ∈ range n, ‖invDyn c (j+1)‖ ≤ weights c (n+1) := by
  rw [← total_eq,total,Finset.sum_range_succ,Finset.sum_range_succ']
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _))

public lemma split (h : Frame c k r v) (p : 0 < k) (q : Clear c n k r) (l : j < n) :
    ‖invDyn c (j+1) * Rings.product (Rings.indices k) v c (critical (j+1) c)‖ ≤
      ‖invDyn c (j+1)‖ * (1/2:ℝ)^k +
        (if ‖critical j c‖^2 ≤ r/(2*(k:ℝ)) then ‖invDyn c (j+1)‖ * 2 else 0) := by
  rw [norm_mul]
  split
  next a =>
    exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left
      (small_scale h p (mem_close.mpr ⟨l,a⟩)) (norm_nonneg _))
  next a =>
    rw [add_zero]
    exact mul_le_mul_of_nonneg_left (far_product h ((q _ l).resolve_left
      (mt (le_div_iff₀' (by positivity)).mpr a))) (norm_nonneg _)

public theorem residual (h : Frame c k r v) (p : 0 < k) (q : Clear c n k r) :
    ‖(∑ i ∈ Rings.indices k, Rings.coeff (Rings.indices k) v c i *
        ((v i-c)*Rings.transform c (n+1) (v i))) - 1‖ ≤
      weights c (n+1) * (1/2:ℝ)^k +
        (∑ j ∈ close c n (r/(2*(k:ℝ))), ‖invDyn c (j+1)‖) * 2 := by
  have a : 0 ∉ Rings.indices k := by simp [Rings.indices]
  have b : (Rings.indices k).Nonempty := ⟨1,Rings.mem.mpr ⟨le_rfl,p⟩⟩
  have e : ∀ j < n+1, ∀ i ∈ Rings.indices k, v i ≠ critical j c :=
    fun _ l _ w ↦ dist_law h p q w l
  have z : Rings.product (Rings.indices k) v c (critical 0 c) = 1 := by
    apply Finset.prod_eq_one
    exact fun i w ↦ div_self (sub_ne_zero.mpr (e 0 (Nat.succ_pos _) i w).symm)
  unfold Rings.transform
  rw [Rings.formula h.injective a b e,Finset.sum_range_succ',z,
    show invDyn c 0 = 1 by simp [invDyn,dyn,orbit],mul_one,add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j g ↦
    split h p q (Finset.mem_range.mp g)).trans ?_)
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_filter,← Finset.sum_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (tail_mass _ _) (by positivity)) le_rfl
end SparsePole
end
end MandelbrotArea.Periods
