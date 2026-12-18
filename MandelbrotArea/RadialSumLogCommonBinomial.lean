module

public import MandelbrotArea.RadialSumLogCommonRows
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

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Closed sums of the binomial terms at arithmetic progressions of returns
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace LogMean

open Susceptibility
open TracePair (Node)
open TracePair.Arithmetic (count)

namespace Common

open Gap

open Post.Laurent

@[expose] public def sectionValue (q : ℕ) (t : ℂ) : ℕ → ℕ → ℂ
  | 0, _ => 1/(1-t^q)
  | j+1, r => ((r.choose (j+1):ℂ) +
      t^q * ∑ i ∈ Finset.range q, sectionValue q t j (r+i)) / (1-t^q)

public theorem section_rational (a : z ∈ Q) (q j r : ℕ) :
    sectionValue q z j r ∈ Q := by
  induction j generalizing r with
  | zero => exact Q.div_mem Q.one_mem (Q.sub_mem Q.one_mem (Q.pow_mem a q))
  | succ j ih =>
    exact Q.div_mem (Q.add_mem (q_nat _) (Q.mul_mem (Q.pow_mem a q)
      (Q.sum_mem fun i _ ↦ ih (r+i)))) (Q.sub_mem Q.one_mem (Q.pow_mem a q))

public lemma choose_step (q j r : ℕ) :
    ((r+q).choose (j+1):ℂ) = (r.choose (j+1):ℂ) +
      ∑ i ∈ Finset.range q, ((r+i).choose j:ℂ) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [← Nat.add_assoc,Nat.choose_succ_succ,Nat.cast_add,ih,Finset.sum_range_succ]
    ring

@[expose] public def bin (q : ℕ) (t : ℂ) (j r m : ℕ) :=
  ((q*m+r).choose j:ℂ) * t^(q*m)

public lemma bin_summable (h : 0 < q) (t : ‖z‖ < 1) {r : ℕ} (u : j ≤ r) :
    Summable (bin q z j r) := by
  have a := hasSum_choose_mul_geometric_of_norm_lt_one j t
  have v : Injective (fun m : ℕ ↦ q*m) := fun _ _ e ↦ Nat.eq_of_mul_eq_mul_left h e
  by_cases d : z = 0
  · subst z
    exact (hasSum_sum_of_ne_finset_zero (L:=SummationFilter.unconditional _) (s:={0})
      (f:=bin q 0 j r) fun m a ↦ by
        rw [Finset.mem_singleton] at a
        rw [bin,zero_pow (Nat.mul_ne_zero h.ne' a),mul_zero]).summable
  have y := ((hasSum_nat_add_iff' (r-j)).mpr a).summable.comp_injective v
  refine (y.div_const (z^(r-j))).congr fun m ↦ ?_
  simp only [comp_apply,bin,add_assoc,Nat.sub_add_cancel u,pow_add]
  rw [← mul_assoc,mul_div_cancel_right₀ _ (pow_ne_zero _ d)]

public theorem section_sum (h : 0 < q) (t : ‖z‖ < 1) {r : ℕ} (u : j ≤ r) :
    HasSum (bin q z j r) (sectionValue q z j r) := by
  have b : ‖z^q‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) t h.ne'
  induction j generalizing r with
  | zero =>
    unfold bin
    simpa only [Nat.choose_zero_right,Nat.cast_one,one_mul,sectionValue,one_div,pow_mul]
      using hasSum_geometric_of_norm_lt_one b
  | succ j ih =>
    have a := (bin_summable h t u).hasSum
    have s (i : ℕ) (_ : i ∈ Finset.range q) := ih (r:=r+i) (by omega)
    have l := (a.add (hasSum_sum s)).mul_left (z^q)
    have e := (hasSum_nat_add_iff' 1).mpr a
    have d := HasSum.unique e (l.congr_fun (g:=fun m ↦ bin q z (j+1) r (m+1)) (by
      intro m
      rw [bin,show q*(m+1)+r=q*m+r+q by ring,choose_step]
      simp only [bin,add_assoc,← Finset.sum_mul]
      rw [show q*(m+1)=q*m+q by ring,pow_add]
      ring))
    have w : 1-z^q ≠ 0 := sub_ne_zero.mpr fun y ↦ b.ne (by rw [← y,norm_one])
    rw [Finset.sum_range_one,show bin q z (j+1) r 0 = (r.choose (j+1):ℂ) by simp [bin]] at d
    suffices f : (∑' m, bin q z (j+1) r m) = sectionValue q z (j+1) r from f ▸ a
    rw [sectionValue,eq_div_iff w]
    linear_combination d

end Common

end LogMean

end
end MandelbrotArea.Periods.RadialSum
