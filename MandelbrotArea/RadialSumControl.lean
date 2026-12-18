module

public import MandelbrotArea.RadialSumLabels
public import MandelbrotArea.IntegerPi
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
# A finite a posteriori test for the algebraic quadrature
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

open ArithmeticTerm (mass)
open PureZeta (lowerPi upperPi)

@[expose] public def trial (n k : ℕ) := ∑ p ∈ Finset.Icc 1 n, share n p * lower p k
@[expose] public def pad (n k : ℕ) := ∑ p ∈ Finset.Icc 1 n, share n p * deficit p k

public lemma trial_error (n k : ℕ) : dist (target n) (trial n k) ≤ pad n k := by
  have t : target n = ∑ p ∈ Finset.Icc 1 n, share n p * area p := by
    rw [target]
    unfold weighted
    rw [divisor_count n (fun p ↦ (p:ℝ) * area p),Finset.sum_div]
    exact Finset.sum_congr rfl fun p _ ↦ by unfold share; ring
  rw [Real.dist_eq,t,trial,pad,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum ?_
  intro p e
  have y := (share_bounds n p).1
  have r := enclose (Finset.mem_Icc.mp e).1 k
  rw [← mul_sub,abs_of_nonneg (mul_nonneg y r.1)]
  exact mul_le_mul_of_nonneg_left r.2 y

public lemma pad_limit (n : ℕ) : Tendsto (pad n) atTop (𝓝 0) := by
  have y : Tendsto (fun k ↦ ∑ p ∈ Finset.Icc 1 n, share n p * deficit p k)
      atTop (𝓝 (∑ p ∈ Finset.Icc 1 n, share n p * 0)) :=
    tendsto_finsetSum _ fun p e ↦ (deficit_limit (Finset.mem_Icc.mp e).1).const_mul _
  unfold pad
  simpa only [mul_zero,Finset.sum_const_zero] using y

public lemma trial_limit (n : ℕ) : Tendsto (trial n) atTop (𝓝 (target n)) := by
  apply Tendsto.congr_dist (tendsto_const_nhds (x:=target n))
  exact squeeze_zero (fun _ ↦ dist_nonneg) (trial_error n) (pad_limit n)

/-- The only nonrational quantities in the acceptance test come from the algebraic sum. -/
@[expose] public def quality (n q k : ℕ) :=
  pad n k + dist (trial n k:ℂ) ((mass lowerPi k:ℂ) * rootsOnly n q) +
    (mass upperPi k - mass lowerPi k) * ‖rootsOnly n q‖

public theorem sound (n q k : ℕ) :
    dist (target n:ℂ) ((π:ℂ) * rootsOnly n q) ≤ quality n q k := by
  have t : dist (target n:ℂ) (trial n k:ℂ) ≤ pad n k := by
    rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,← dist_eq_norm]
    exact trial_error n k
  have d := PureZeta.encloses k
  have v : dist ((mass lowerPi k:ℂ) * rootsOnly n q) ((π:ℂ) * rootsOnly n q) ≤
      (mass upperPi k - mass lowerPi k) * ‖rootsOnly n q‖ := by
    rw [dist_comm,dist_eq_norm,← sub_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr d.1)]
    exact mul_le_mul_of_nonneg_right (sub_le_sub d.2 le_rfl) (norm_nonneg _)
  exact (dist_triangle _ _ _).trans (add_le_add
    ((dist_triangle _ _ _).trans (add_le_add t le_rfl)) v)

public theorem quality_limit (n q : ℕ) :
    Tendsto (quality n q) atTop (𝓝 (dist (target n:ℂ) ((π:ℂ) * rootsOnly n q))) := by
  have v : Tendsto (fun k ↦ (trial n k:ℂ)) atTop (𝓝 (target n:ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (trial_limit n)
  have u : Tendsto (fun k ↦ (mass lowerPi k:ℂ)) atTop (𝓝 (π:ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp PureZeta.low_limit
  have y := (PureZeta.high_limit.sub PureZeta.low_limit).mul_const ‖rootsOnly n q‖
  have z := ((pad_limit n).add (v.dist (u.mul_const (rootsOnly n q)))).add y
  rw [zero_add,sub_self,zero_mul,add_zero] at z
  exact z

@[expose] public def tolerance (n : ℕ) := (1:ℝ) / n + 1 / (n+1:ℝ)

@[expose] public def accept (n k q : ℕ) :=
  n < q ∧ q ≤ k ∧ q.Prime ∧ quality n q k < tolerance n

/-- For every N the search over k and the primes q at most k terminates. -/
public theorem found (n : ℕ) : ∃ k, ∃ q, accept n k q := by
  obtain ⟨q,r,h⟩ := available n
  have t : dist (target n:ℂ) ((π:ℂ)*rootsOnly n q) < tolerance n := by
    rw [rootsOnly_eq h,tolerance]
    exact (readout_error h).trans_lt (lt_add_of_pos_right _ (by positivity))
  obtain ⟨k,e,u⟩ := ((eventually_ge_atTop q).and
    ((quality_limit n q).eventually (gt_mem_nhds t))).exists
  exact ⟨k,q,h.later,e,h.prime,u⟩

open scoped Classical

/-- The first successful grid depth. -/
@[expose] public def depth (n : ℕ) := Nat.find (found n)

public theorem depth_spec (n : ℕ) : ∃ q, accept n (depth n) q := Nat.find_spec (found n)

/-- The first successful prime at that depth. -/
@[expose] public def resolution (n : ℕ) := Nat.find (depth_spec n)

public theorem accepts (n : ℕ) : accept n (depth n) (resolution n) := Nat.find_spec (depth_spec n)

public theorem accuracy (n : ℕ) :
    dist (target n:ℂ) ((π:ℂ)*rootsOnly n (resolution n)) < tolerance n :=
  (sound n _ _).trans_lt (accepts n).2.2.2

public theorem tolerance_limit : Tendsto tolerance atTop (𝓝 0) := by
  have v := tendsto_natCast_atTop_atTop (R:=ℝ)
  have y := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop v
  have z := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop
    (tendsto_atTop_mono (fun i ↦ le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)) v)
  have t := y.add z
  rw [zero_add] at t
  exact t

/-- All additional choices of analytic continuation width have been eliminated. -/
public theorem unweighted_explicit :
    Tendsto (fun n ↦ (-2 * (π:ℂ)) * rootsOnly n (resolution n)) atTop
      (𝓝 (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w)) := by
  have v : Tendsto (fun n ↦ (target n:ℂ)) atTop (𝓝 (volume.real attracting:ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp mean
  have y : Tendsto (fun n ↦ (π:ℂ)*rootsOnly n (resolution n)) atTop
      (𝓝 (volume.real attracting:ℂ)) := by
    exact v.congr_dist (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ (accuracy n).le) tolerance_limit)
  have e := moment_zero
  simp only [moment,pow_zero,one_mul] at e
  rw [e]
  exact (y.const_mul (-2:ℂ)).congr fun _ ↦ (mul_assoc _ _ _).symm

end
end MandelbrotArea.Periods.RadialSum
