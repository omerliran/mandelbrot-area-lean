module

public import MandelbrotArea.RadialSumForwardTransfer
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
# The trace identity for the forward moments
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Forward

open Susceptibility
open Lauricella (K)

open Polynomial

@[expose] public def diagonal (p n : ℕ) (c : ℂ) :=
  ∑ m ∈ Finset.range (2^n), (image c p n m).coeff m

public lemma basis_back (t : 0 < n) (h : c ∉ forbidden n) (e : z ∈ fixed c n)
    (p : ℕ) :
    back c p n (fun w ↦ (interpolant c n z).eval w) z =
      ∑ m ∈ Finset.range (2^n), (image c p n m).eval z * (interpolant c n z).coeff m := by
  have b : (interpolant c n z).natDegree < 2^n := by
    rw [interpolant,Lagrange.natDegree_basis injective_id.injOn e,card_regular t h]
    have l : 0 < 2^n := by positivity
    omega
  have l : (fun w ↦ (interpolant c n z).eval w) =
      fun w ↦ ∑ m ∈ Finset.range (2^n), (interpolant c n z).coeff m * w^m := by
    funext w
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' _ b]
    simp only [eval_finsetSum,eval_mul,eval_pow,eval_C,eval_X]
  rw [l,back_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [back_mul,image_eval,mul_comm]

public lemma trace_basis (t : 0 < n) (h : c ∉ forbidden n) (u : p < 2^n) :
    diagonal p n c = ∑ z ∈ fixed c n, back c p n (fun w ↦ (interpolant c n z).eval w) z := by
  rw [Finset.sum_congr rfl (fun _ e ↦ basis_back t h e p),Finset.sum_comm,diagonal]
  refine Finset.sum_congr rfl fun m e ↦ ?_
  have b : (image c p n m).degree < (fixed c n).card := by
    rw [card_regular t h]
    rw [Finset.mem_range] at e
    have y : (image c p n m).natDegree < 2^n :=
      (bounded (Nat.le_sub_one_of_lt u) (Nat.le_sub_one_of_lt e) c n).trans_lt (by omega)
    exact degree_le_natDegree.trans_lt (by exact_mod_cast y)
  have l := Lagrange.eq_interpolate (v:=id) injective_id.injOn b
  conv_lhs => rw [l,Lagrange.interpolate_apply]
  simp only [finsetSum_coeff,coeff_C_mul,id_eq,interpolant]

public theorem trace_eq (t : 0 < n) (h : c ∉ forbidden n) (u : p < 2^n) :
    diagonal p n c = ∑ z ∈ fixed c n, mulAt c z n^(p+1)/(mulAt c z n-1) := by
  have b : (image c p n 0).natDegree < 2^n-1 := by
    rcases Nat.eq_zero_or_pos p with rfl|e
    · exact (bounded (le_refl 0) le_rfl c n).trans_lt (Nat.sub_pos_of_lt
        (one_lt_pow₀ (by decide) t.ne'))
    exact (strict e c n).trans_le (Nat.le_sub_one_of_lt u)
  have r := index_zero t h b
  simp only [image_eval,pow_zero] at r
  rw [trace_basis t h u,Finset.sum_congr rfl (fun _ e ↦ diagonal_entry t h e p)]
  simp only [sub_div,Finset.sum_sub_distrib,r,sub_zero]

public theorem moment_eq (t : 0 < n) (h : c ∉ forbidden n) (u : p+1 < 2^n) :
    ∑ z ∈ fixed c n, mulAt c z n^(p+1) = diagonal (p+1) n c - diagonal p n c := by
  rw [trace_eq t h u,trace_eq t h (show p < 2^n by omega),← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z e ↦ ?_
  have b := sub_ne_zero.mpr (regular_mul t h e)
  rw [← sub_div,pow_succ _ (p+1),eq_div_iff b]
  ring

end TracePair.Forward

end
end MandelbrotArea.Periods.RadialSum
