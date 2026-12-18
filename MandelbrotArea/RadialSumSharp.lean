module

public import MandelbrotArea.RadialSumProfile
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A direct tail bound for the squared-radius quadrature
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Spectrum

open Lauricella (taylor)

public lemma disk_bound (U : ↑components) (d : ‖w‖ = 1) : ‖extended U w‖ ≤ 2 := by
  have v : w ∈ closure (ball (0:ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]
    exact mem_closedBall_zero_iff.mpr d.le
  have g : extended U w ∈ closure M := by
    exact mem_closure_iff_frequently.mpr ((at_circle U d.le).continuousAt.tendsto.frequently
      ((mem_closure_iff_frequently.mp v).mono (fun _ h ↦ component_sub U
        (inside U (mem_ball_zero_iff.mp h)))))
  have t : IsClosed M := M_eq_multibrot ▸ isCompact_multibrot.isClosed
  rw [t.closure_eq] at g
  exact critical_bound g 0

public lemma two (U : ↑components) (i : ℕ) : ‖taylor (extended U) i‖ ≤ 2 := by
  have v := Collar.spec U
  have h : DiffContOnCl ℂ (extended U) (ball 0 1) :=
    (v.analytic.differentiableOn.mono
      (closure_ball_subset_closedBall.trans (closedBall_subset_closedBall
        (le_add_of_nonneg_right v.pos.le)))).diffContOnCl
  have t := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i zero_lt_one h
    (fun _ e ↦ disk_bound U (mem_sphere_zero_iff_norm.mp e))
  rw [Lauricella.taylor,norm_div,Complex.norm_natCast,
    div_le_iff₀ (by exact_mod_cast Nat.factorial_pos i)]
  exact t.trans_eq (by ring)

public lemma mode_exact (h : 0 < q) (i : ℕ) (c : ℂ) : average q (mode i i c) = c := by
  have t (k : ℕ) : mode i i c (rotor q ^ k) = c := by
    rw [mode,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,unit h]
    simp
  rw [average]
  simp_rw [t]
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm,
    mul_div_cancel_right₀ _ (by exact_mod_cast h.ne')]

public lemma mode_le (h : 0 < q) (i j : ℕ) (c : ℂ) :
    ‖average q (mode i j c) - (if i = j then c else 0)‖ ≤ ‖c‖ := by
  by_cases e : i = j
  · subst j
    rw [mode_exact h,ite_eq_left (rfl : i=i),sub_self,norm_zero]
    exact norm_nonneg _
  rw [ite_eq_right e,sub_zero]
  apply average_le h
  intro w v
  rw [mode,norm_mul,norm_mul,norm_pow,Complex.norm_conj,norm_pow,v,
    one_pow,one_pow,mul_one,mul_one]

@[expose] public def rest (r : ℝ) (q i : ℕ) := if i < q then 0 else r^i

public lemma rest_sum (h : 0 ≤ r) (l : r < 1) (q : ℕ) :
    HasSum (rest r q) (r^q * (1-r)⁻¹) := by
  apply (hasSum_nat_add_iff' q).mp
  rw [Finset.sum_eq_zero (fun i e ↦ show rest r q i = 0 by
    rw [rest,ite_eq_left (Finset.mem_range.mp e)]),sub_zero]
  refine ((hasSum_geometric_of_lt_one h l).mul_left (r^q)).congr_fun ?_
  intro i
  rw [rest,ite_eq_right (by omega),pow_add,mul_comm]

public lemma correlation_tail (U : ↑components) (h : 0 ≤ r) (a : 0 < q) (i j : ℕ) :
    ‖average q (mode i j (correlation U r (i,j))) -
      (if i = j then correlation U r (i,j) else 0)‖ ≤
      4 * (rest r q i * r^j + r^i * rest r q j) := by
  have t (n : ℕ) : ‖ray U r n‖ ≤ 2 * r^n := by
    rw [ray,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg h]
    exact mul_le_mul_of_nonneg_right (two U n) (pow_nonneg h _)
  have y : ‖correlation U r (i,j)‖ ≤ 4 * (r^i * r^j) := by
    rw [correlation,norm_mul,Complex.norm_conj]
    exact (mul_le_mul (t i) (t j) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  by_cases d : i < q ∧ j < q
  · rw [RadialSum.diagonal d.1 d.2,sub_self,norm_zero,rest,rest,ite_eq_left d.1,ite_eq_left d.2]
    simp
  refine ((mode_le a i j _).trans y).trans ?_
  rw [rest,rest]
  split_ifs with b c d'
  · exact False.elim (d ⟨b,c⟩)
  · rw [zero_mul,zero_add]
  · rw [mul_zero,add_zero]
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by norm_num)

public theorem exact_alias (U : ↑components) (h : 0 ≤ r) (l : r < 1) (a : 0 < q) :
    ‖average q (fun w ↦ extended U ((r:ℂ)*w) * conj (extended U ((r:ℂ)*w))) -
      (diagonal U r:ℂ)‖ ≤ 8 * r^q * ((1-r)⁻¹)^2 := by
  have t : HasSum (fun ij : ℕ × ℕ ↦ average q (mode ij.1 ij.2 (correlation U r ij)))
      (average q fun w ↦ extended U ((r:ℂ)*w) * conj (extended U ((r:ℂ)*w))) :=
    (hasSum_sum (s:=Finset.range q) (f:=fun k ij ↦
      mode ij.1 ij.2 (correlation U r ij) (rotor q ^ k))
      (a:=fun k ↦ extended U ((r:ℂ)*rotor q ^ k) * conj (extended U ((r:ℂ)*rotor q ^ k)))
      fun k _ ↦ correlation_sum U h l (unit a k)).div_const _
  have u := hasSum_geometric_of_lt_one h l
  have v := rest_sum h l q
  have c := u.mul v (summable_mul_of_summable_norm u.summable.norm v.summable.norm)
  have d := v.mul u (summable_mul_of_summable_norm v.summable.norm u.summable.norm)
  have b := (d.add c).mul_left 4
  exact ((t.sub (diagonal_sum U h l)).norm_le_of_bounded b
    (fun ij ↦ correlation_tail U h a ij.1 ij.2)).trans_eq (by ring)

end Spectrum

end
end MandelbrotArea.Periods.RadialSum
