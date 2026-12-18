module

public import MandelbrotArea.ExactTypes
import Mathlib.Analysis.Complex.BorelCaratheodory
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# No neutral cycles for algebraic integer parameters

A periodic point is integral by the monic orbit equation. Its
multiplier is twice another algebraic integer. Unit modulus would
make 1/2 an algebraic integer by complex conjugation.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.CenterCount
noncomputable section

variable {a c x z : ℂ} {r R A B : ℝ} {n m k : ℕ}

open Polynomial Renorm.Transverse

public lemma integral_cycle (h : IsIntegral ℤ c) (l : 0 < n) (e : (orbit c z n).1 = z) :
    IsIntegral ℤ z := by
  let b : integralClosure ℤ ℂ := ⟨c,h⟩
  have g (i : ℕ) : aeval z (iteratePoly b i) = (orbit c z i).1 := by
    induction i with
    | zero => simp [iteratePoly,orbit]
    | succ i ih =>
      rw [iteratePoly,map_add,map_pow,ih,aeval_C]
      rfl
  refine isIntegral_trans (A := integralClosure ℤ ℂ) z
    ⟨periodPoly b n,monic_period b l,?_⟩
  change aeval z (periodPoly b n) = 0
  rw [periodPoly,map_sub,g,e,aeval_X,sub_self]

public lemma orbit_integral (h : IsIntegral ℤ c) (v : IsIntegral ℤ z) (i : ℕ) :
    IsIntegral ℤ (orbit c z i).1 ∧ IsIntegral ℤ (orbit c z i).2 := by
  induction i with
  | zero => exact ⟨v,isIntegral_one⟩
  | succ i ih =>
    have two : IsIntegral ℤ (2:ℂ) := by
      rw [← one_add_one_eq_two]
      exact isIntegral_one.add isIntegral_one
    exact ⟨(ih.1.pow 2).add h,(two.mul ih.1).mul ih.2⟩

public theorem no_neutral (h : IsIntegral ℤ c) : c ∉ neutral := by
  intro m
  obtain ⟨i,z,e,u⟩ := mem_iUnion.mp m
  have t := integral_cycle h (Nat.succ_pos i) e
  have g := orbit_integral h t i
  have v : IsIntegral ℤ (starRingEnd ℂ (orbit c z (i+1)).2) :=
    (orbit_integral h t (i+1)).2.map_of_comp_eq (RingHom.id ℤ) (starRingEnd ℂ)
      (by ext; simp)
  refine no_halves _ ((g.1.mul g.2).mul v) ?_
  have p : (orbit c z (i+1)).2 ≠ 0 := norm_ne_zero_iff.mp (by rw [u]; norm_num)
  rw [← mul_assoc,← mul_assoc,show 2*(orbit c z i).1*(orbit c z i).2 =
    (orbit c z (i+1)).2 from rfl,← Complex.inv_eq_conj u,mul_inv_cancel₀ p]

public theorem Exact.repelling (h : Exact k n c) (p : 0 < k) : Repelling c := by
  refine repelling_of_exceptional (h.exceptional p).2 (no_neutral ?_)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have e := (mem (by omega)).mp h.1
  rw [at_succ] at e
  exact integral_critical_sum e (by omega)

end
end MandelbrotArea.Periods.CenterCount
