module

public import MandelbrotArea.PushRingArea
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
# An exact finite interpolation identity for a pole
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

@[expose] public def coeff (s : Finset ℕ) (v : ℕ → ℂ) (c : ℂ) (i : ℕ) :=
  ∏ j ∈ s.erase i, (c-v j)/(v i-v j)

public lemma unity (a : Set.InjOn v s) (b : s.Nonempty) (c : ℂ) :
    ∑ i ∈ s, coeff s v c i = 1 := by
  have h := congrArg (Polynomial.eval c) (Lagrange.sum_basis a b)
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_one,Lagrange.basis,
    Polynomial.eval_prod,Lagrange.basisDivisor,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_sub,Polynomial.eval_X] at h
  simp only [coeff,div_eq_inv_mul]
  exact h

public lemma insert_node (a : Set.InjOn v s) (b : 0 ∉ s)
    (e : ∀ i ∈ s, v i ≠ y) (c : ℂ) :
    (∏ j ∈ s, (c-v j)/(y-v j)) +
      ∑ i ∈ s, coeff s v c i * ((c-y)/(v i-y)) = 1 := by
  let w := Function.update v 0 y
  have z : w 0 = y := Function.update_self ..
  have eq (i : ℕ) (t : i ∈ s) : w i = v i :=
    Function.update_of_ne (show i ≠ 0 by rintro rfl;exact b t) ..
  have j : Set.InjOn w (↑(insert 0 s : Finset ℕ) : Set ℕ) := by
    rw [Finset.coe_insert,Set.injOn_insert (by simpa using b)]
    refine ⟨fun i p j q f ↦ a p q ((eq i p).symm.trans (f.trans (eq j q))),?_⟩
    rintro ⟨i,p,h⟩
    exact e _ p ((eq i p).symm.trans (h.trans z))
  have t := unity j (Finset.insert_nonempty ..) c
  rw [Finset.sum_insert b] at t
  refine Eq.trans ?_ t
  congr 1
  · rw [coeff,Finset.erase_insert b,z]
    exact Finset.prod_congr rfl fun i p ↦ by rw [eq i p]
  refine Finset.sum_congr rfl fun i p ↦ ?_
  have o : 0 ≠ i := fun h ↦ b (h.symm ▸ p)
  rw [coeff,coeff,Finset.erase_insert_of_ne o,Finset.prod_insert (fun m ↦ b
    (Finset.mem_of_mem_erase m)),z,eq i p,mul_comm _ ((c-y)/(v i-y))]
  congr 1
  exact Finset.prod_congr rfl fun k h ↦ by rw [eq k (Finset.mem_of_mem_erase h)]

public theorem atom (a : Set.InjOn v s) (b : 0 ∉ s) (l : s.Nonempty)
    (e : ∀ i ∈ s, v i ≠ y) (c : ℂ) :
    ∑ i ∈ s, coeff s v c i * ((v i-c)/(v i-y)) = ∏ j ∈ s, (c-v j)/(y-v j) := by
  have t := insert_node a b e c
  apply add_right_cancel (b:=∑ i ∈ s, coeff s v c i * ((c-y)/(v i-y)))
  rw [t,← Finset.sum_add_distrib]
  apply Eq.trans _ (unity a l c)
  exact Finset.sum_congr rfl fun i p ↦ by
    rw [← mul_add,← add_div,sub_add_sub_cancel,div_self (sub_ne_zero.mpr (e i p)),mul_one]

end Rings

end
end MandelbrotArea.Periods.Pushforward
