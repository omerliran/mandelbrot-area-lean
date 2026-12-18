module

public import MandelbrotArea.BackwardScalar
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Topology.Homotopy.Contractible

/-!
Allocate the scalar budget along the orbit. Each step spends
its exact quadratic majorant. The remaining tail supplies the
error radius at the next visit.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

namespace Backward

variable {a c z t : ℂ} {r R K : ℝ} {i n q : ℕ}
    {g f : ℂ → ℂ} {x v : ℕ → ℂ} {E : ℕ → ℝ}
variable {y b : ℝ}

@[expose] public def allowance (x v : ℕ → ℂ) (r b : ℝ) (i : ℕ) :=
  weight x i * (b - total x v r b i)

public lemma allowance_zero (x v : ℕ → ℂ) (r b : ℝ) : allowance x v r b 0 = b := by
  simp [allowance,weight_zero,total]

public lemma ratio_nonneg (p : 0 < r) (u : 0 ≤ b) (i : ℕ) :
    0 ≤ envelope x v r b i / ‖x i‖ := div_nonneg
  (add_nonneg (mul_nonneg p.le (norm_nonneg _)) (mul_nonneg u (weight_nonneg _ _))) (norm_nonneg _)

public lemma allowance_le (x v : ℕ → ℂ) (r b : ℝ) (i : ℕ) :
    size r v (allowance x v r b) i ≤ envelope x v r b i := by
  unfold size envelope allowance
  rw [mul_comm b]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_self _ (total_nonneg _ _ _ _ _)) (weight_nonneg _ _))

namespace Linear
variable (h : Linear c n x v)
include h

public lemma spend (l : i < n) :
    allowance x v r b (i+1) + envelope x v r b i ^ 2 =
      2*‖x i‖ * allowance x v r b i := by
  have p := h.pos_weight l
  rw [allowance,allowance,total,total,Finset.sum_range_succ,
    ← sub_sub, mul_sub _ _ (_ / _),mul_div_cancel₀ _ p.ne',weight_step]
  ring

public theorem plan (p : 0 < r) (u : 0 ≤ b) (d : total x v r b n = b)
    (l : ∑ i ∈ Finset.range n, envelope x v r b i / ‖x i‖ < 1) :
    Plan c r n x v (allowance x v r b) := by
  have a (i) (hi : i ≤ n) : 0 ≤ allowance x v r b i :=
    mul_nonneg (weight_nonneg _ _) (sub_nonneg.mpr ((total_mono _ _ _ _ hi).trans_eq d))
  refine ⟨p,h.visit,h.jet,h.end_x,h.end_v,by rw [allowance,d,sub_self,mul_zero],a,?_,?_⟩
  · intro i hi
    have t := Finset.single_le_sum (f := fun i ↦ envelope x v r b i / ‖x i‖)
      (fun j _ ↦ ratio_nonneg p u j) (Finset.mem_range.mpr hi)
    exact (allowance_le x v r b i).trans_lt ((div_lt_one (norm_pos_iff.mpr (h.ne _ hi))).mp
      (t.trans_lt l))
  · intro i hi
    rw [← h.spend hi]
    exact add_le_add le_rfl (pow_le_pow_left₀
      (add_nonneg (mul_nonneg p.le (norm_nonneg _)) (a _ hi.le)) (allowance_le x v r b i) 2)

end Linear


namespace Plan
variable (h : Plan c r n x v E)
include h

public theorem cost_le (l : ∑ i ∈ Finset.range n, size r v E i / ‖x i‖ < 1) :
    cost r x v E n ≤ 3 := by
  have b := h.pos
  have w := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (norm_sum_le (Finset.range n) (fun i ↦ v i/x i)) (by norm_num : (0:ℝ) ≤ 2)) b.le
  unfold cost
  refine (add_le_add w le_rfl).trans ?_
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  refine le_trans (b := 3 * ∑ i ∈ Finset.range n, size r v E i / ‖x i‖)
    ?_ (by linarith)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i hi
  have d := Finset.mem_range.mp hi
  have u := (div_lt_one (h.pos_x d)).mpr (h.small i d)
  have k := pow_le_of_le_one (div_nonneg (h.size_nonneg d.le) (norm_nonneg _)) u.le (by decide : (2:ℕ) ≠ 0)
  rw [correction,norm_div]
  unfold size at *
  rw [add_div] at k ⊢
  simp only [mul_div_assoc] at k ⊢
  linarith

end Plan

end Backward

end
end MandelbrotArea.Rigidity
