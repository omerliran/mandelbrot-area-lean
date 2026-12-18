module

public import MandelbrotArea.RadialSumAlgebraic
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
# Exact projection to nontrivial multipliers of large order
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

open Lauricella (K)
open Polynomial

/-- Keep just the new multipliers gained on refining a cyclic mesh by q. -/
@[expose] public def fresh (k q : ℕ) := nontrivial (q*k) \ nontrivial k

public lemma fresh_iff (a : 0 < k) (b : 0 < q) :
    w ∈ fresh k q ↔ w ^ (q*k) = 1 ∧ w ^ k ≠ 1 := by
  rw [fresh,Finset.mem_sdiff,nontrivial,nontrivial,Finset.mem_erase,Finset.mem_erase,
    mem_nthRootsFinset (Nat.mul_pos b a),mem_nthRootsFinset a]
  exact ⟨fun e ↦ ⟨e.1.2,fun d ↦ e.2 ⟨e.1.1,d⟩⟩,fun e ↦
    ⟨⟨fun t ↦ e.2 (by rw [t,one_pow]),e.1⟩,fun t ↦ e.2 t.2⟩⟩

public theorem large_order (a : 0 < k) (h : q.Prime) (e : w ∈ fresh k q) :
    q ∣ orderOf w ∧ q ≤ orderOf w := by
  obtain ⟨y,d⟩ := (fresh_iff a h.pos).mp e
  have t := orderOf_dvd_of_pow_eq_one y
  have u : q ∣ orderOf w := by
    by_contra l
    have j := (h.coprime_iff_not_dvd.mpr l).symm.dvd_of_dvd_mul_left t
    exact d (((IsPrimitiveRoot.orderOf w).pow_eq_one_iff_dvd _).mpr j)
  exact ⟨u,Nat.le_of_dvd (Nat.pos_of_dvd_of_pos t (Nat.mul_pos h.pos a)) u⟩

@[expose] public def residue (p k q : ℕ) :=
  (∑ w ∈ fresh k q, trace p w) / ((q:ℂ)*k)

public lemma refine_shell (l : 0 < p) (a : 0 < k) (b : 0 < q) :
    (π:ℂ) * residue p k q = shell p (q*k) - shell p k / q := by
  have t : nontrivial k ⊆ nontrivial (q*k) := by
    intro w e
    rw [nontrivial,Finset.mem_erase,mem_nthRootsFinset a] at e
    rw [nontrivial,Finset.mem_erase,mem_nthRootsFinset (Nat.mul_pos b a)]
    exact ⟨e.1,by rw [Nat.mul_comm,pow_mul,e.2,one_pow]⟩
  have i := split_shell l (Nat.mul_pos b a)
  rw [Nat.cast_mul] at i
  have v : (q:ℂ) ≠ 0 := by exact_mod_cast b.ne'
  have d : (k:ℂ) ≠ 0 := by exact_mod_cast a.ne'
  rw [residue,fresh,Finset.sum_sdiff_eq_sub t]
  change (π:ℂ) * ((outgoing p (q*k) - outgoing p k) / _) = _
  field_simp
  linear_combination split_shell l a - i

/-- This normalized shell uses no multiplier of order below q for prime q. -/
@[expose] public def remote (m q : ℕ) :=
  ∑ p ∈ m.divisors, (p:ℂ) * residue p (m/p) q

public theorem remote_eq (h : q.Prime) (a : m < q) (u : 0 < m) :
    (π:ℂ) * remote m q = high m q := by
  rw [remote,Finset.mul_sum,shift h a u]
  calc
    _ = ∑ p ∈ m.divisors, ((p:ℂ) * shell p (q*(m/p)) - (p:ℂ) * shell p (m/p) / q) := by
      refine Finset.sum_congr rfl ?_
      intro p e
      have b := (Nat.mem_divisors.mp e).1
      have v := Nat.pos_of_dvd_of_pos b u
      have d := Nat.div_pos (Nat.le_of_dvd u b) v
      rw [mul_left_comm,refine_shell v d h.pos]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib,← Finset.sum_div]
      simp only [shell]
      rw [sample_cancellation u,zero_div,sub_zero]

public theorem alg_remote (a : 0 < m) (b : 0 < q) : remote m q ∈ K := by
  apply K.sum_mem
  intro p e
  have t := (Nat.mem_divisors.mp e).1
  have u := Nat.pos_of_dvd_of_pos t a
  refine K.mul_mem (K.natCast_mem _) (K.div_mem (K.sum_mem ?_)
    (K.mul_mem (K.natCast_mem _) (K.natCast_mem _)))
  intro w v
  exact alg_trace (Finset.mem_sdiff.mp v).1 u
    (Nat.mul_pos b (Nat.div_pos (Nat.le_of_dvd a t) u))

/-- A sequence using only finite algebraic operations and polynomial solutions. -/
@[expose] public def rootsOnly (n q : ℕ) :=
  (∑ m ∈ Finset.Icc 1 n, remote m q) / (n:ℂ)

public theorem rootsOnly_eq (e : Ready n q r) : (π:ℂ) * rootsOnly n q = readout n q := by
  rw [readout,rootsOnly,← mul_div_assoc,Finset.mul_sum]
  exact congrArg (· / (n:ℂ)) (Finset.sum_congr rfl fun m v ↦ remote_eq e.prime
    (lt_of_le_of_lt (Finset.mem_Icc.mp v).2 e.later) (Finset.mem_Icc.mp v).1)

public theorem algebraic (n : ℕ) (b : 0 < q) : IsAlgebraic ℚ (rootsOnly n q) :=
  mem_algebraicClosure_iff.mp (K.div_mem
    (K.sum_mem fun _ e ↦ alg_remote (Finset.mem_Icc.mp e).1 b) (K.natCast_mem _))

public theorem unweighted_roots {Q : ℕ → ℕ} (b : ∀ n, ∃ r, Ready n (Q n) r) :
    Tendsto (fun n ↦ (-2 * (π:ℂ)) * rootsOnly n (Q n)) atTop
      (𝓝 (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w)) := by
  refine (unweighted b).congr (fun n ↦ ?_)
  rw [mul_assoc,rootsOnly_eq (b n).choose_spec]

end
end MandelbrotArea.Periods.RadialSum
