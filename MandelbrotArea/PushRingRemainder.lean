module

public import MandelbrotArea.PushRingIdentity
public import MandelbrotArea.PushRingChoose
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Liouville
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Koebe.DiskArea
import Ray.Misc.Complex
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Exponential accuracy for interpolation at the critical value
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm Renorm.Visits Renorm.Recurrence

namespace Rings

variable {s : Finset ℕ} {v : ℕ → ℂ}

@[expose] public def product (s : Finset ℕ) (v : ℕ → ℂ) (c y : ℂ) :=
  ∏ i ∈ s, (c-v i)/(y-v i)

public lemma product_small (h : ∀ i ∈ s, 3*dist (v i) c ≤ dist y c) :
    ‖product s v c y‖ ≤ (1/2:ℝ)^s.card := by
  rw [product,norm_prod,← Finset.prod_const]
  apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
  intro i p
  rw [norm_div,← dist_eq_norm,← dist_eq_norm]
  rcases dist_nonneg (x:=y) (y:=v i) |>.eq_or_lt with e|e
  · rw [← e,div_zero];norm_num
  rw [div_le_iff₀ e]
  linarith only [h i p,dist_triangle y (v i) c,dist_comm c (v i)]

public lemma formula (a : Set.InjOn v s) (b : 0 ∉ s) (l : s.Nonempty)
    (e : ∀ j < n, ∀ i ∈ s, v i ≠ X j) (c : ℂ) (D : ℕ → ℂ) :
    ∑ i ∈ s, coeff s v c i * ((v i-c)*poles n X D (v i)) =
      ∑ j ∈ Finset.range n, D j * product s v c (X j) := by
  simp only [poles,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j q ↦ ?_
  rw [product,← atom a b l (e j (Finset.mem_range.mp q)),Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

public theorem remainder (u : clearance c n B) (p : 0 < B) (l : 0 < n)
    (a : Set.InjOn v s) (b : 0 ∉ s) (t : s.Nonempty)
    (h : ∀ i ∈ s, 0 < dist (v i) c ∧ 3*dist (v i) c ≤ B^2) :
    ‖(∑ i ∈ s, coeff s v c i * ((v i-c)*transform c n (v i))) - 1‖ ≤
      weights c n * (1/2:ℝ)^s.card := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  have e : ∀ j < n+1, ∀ i ∈ s, v i ≠ critical j c := by
    rintro (_|j) g i q
    · exact (dist_pos.mp (h i q).1)
    intro d
    have f := (h i q).2
    rw [d] at f
    linarith only [f,away u p g,sq_pos_of_pos p]
  have z : product s v c (critical 0 c) = 1 := by
    apply Finset.prod_eq_one
    exact fun i q ↦ div_self (sub_ne_zero.mpr (dist_pos.mp (h i q).1).symm)
  unfold transform
  rw [formula a b t e,Finset.sum_range_succ',z,
    show invDyn c 0 = 1 by simp [invDyn,dyn,orbit],mul_one,add_sub_cancel_right]
  apply (norm_sum_le _ _).trans
  rw [← total_eq,total,Finset.sum_range_succ,Finset.sum_range_succ',
    add_mul,add_mul,Finset.sum_mul]
  apply le_add_of_le_of_nonneg _ (by positivity)
  apply le_add_of_le_of_nonneg _ (by positivity)
  refine Finset.sum_le_sum fun j q ↦ ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (product_small fun i d ↦
    (h i d).2.trans (away u p (Nat.succ_lt_succ (Finset.mem_range.mp q)))) (norm_nonneg _)

end Rings

end
end MandelbrotArea.Periods.Pushforward
