module

public import MandelbrotArea.RadialSumMovingPower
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
# Reconstructing a monic polynomial from a finite table of power sums
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Moving

open Susceptibility
open Lauricella (K)

open scoped Classical
open Polynomial

variable {ι : Type*} [Fintype ι] (G : ι → ℂ) (Q : ℕ → ℂ)

@[expose] public def monicPart := Lagrange.nodal Finset.univ G
@[expose] public def other (u : ι) := Lagrange.nodal (Finset.univ.erase u) G

public lemma monic : (monicPart G).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _

public lemma size : (monicPart G).natDegree = Fintype.card ι := by
  rw [monicPart,Lagrange.natDegree_nodal,Finset.card_univ]

public lemma smaller (u : ι) : (other G u).natDegree < Fintype.card ι := by
  rw [other,Lagrange.natDegree_nodal,← Finset.card_univ]
  exact Finset.card_erase_lt_of_mem (Finset.mem_univ _)

public lemma decompose (u : ι) :
    monicPart G = (X - C (G u)) * other G u :=
  Lagrange.nodal_eq_mul_nodal_erase (Finset.mem_univ u)

public lemma divided (u : ι) (n : ℕ) :
    (other G u).coeff n = (monicPart G).coeff (n+1) + G u * (other G u).coeff (n+1) := by
  rw [decompose G u,sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul,sub_add_cancel]

public lemma sum_others :
    (∑ u : ι, C (G u) * other G u) =
      X * derivative (monicPart G) - C (Fintype.card ι:ℂ) * monicPart G := by
  have e : derivative (monicPart G) = ∑ u : ι, other G u := Lagrange.derivative_nodal
  have d : C (Fintype.card ι:ℂ) * monicPart G = ∑ _u : ι, monicPart G := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,map_natCast]
  rw [e,d,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [decompose G u]
  ring

public theorem weighted_others (b : n ≤ Fintype.card ι) :
    ∑ u : ι, G u * (other G u).coeff (Fintype.card ι - n) =
      -(n:ℂ) * (monicPart G).coeff (Fintype.card ι-n) := by
  have e := congrArg (fun P : ℂ[X] ↦ P.coeff (Fintype.card ι-n)) (sum_others G)
  simp only [finsetSum_coeff,coeff_C_mul,coeff_sub,Split.derivative_coeff,Nat.cast_sub b] at e
  rw [e]
  ring

public lemma expand_other (u : ι) (b : n ≤ Fintype.card ι) :
    (other G u).coeff (Fintype.card ι-n) = ∑ i ∈ Finset.range n,
      (monicPart G).coeff (Fintype.card ι-i) * G u ^ (n-i-1) := by
  induction n with
  | zero => simp [coeff_eq_zero_of_natDegree_lt (smaller G u)]
  | succ n ih =>
    rw [divided G u,show Fintype.card ι-(n+1)+1 = Fintype.card ι-n by omega,
      ih (by omega),Finset.sum_range_succ,show n+1-n-1=0 by omega,pow_zero,mul_one,
      add_comm,Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i e ↦ ?_
    have t := Finset.mem_range.mp e
    rw [show n+1-i-1 = n-i-1+1 by omega,pow_succ]
    ring

public theorem newton (b : n ≤ Fintype.card ι) :
    -(n:ℂ) * (monicPart G).coeff (Fintype.card ι-n) =
      ∑ i ∈ Finset.range n, (monicPart G).coeff (Fintype.card ι-i) * ∑ u, G u^(n-i) := by
  rw [← weighted_others G b]
  simp only [expand_other G _ b,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i e ↦ ?_
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have t := Finset.mem_range.mp e
  rw [mul_left_comm _ ((monicPart G).coeff _),← pow_succ',Nat.sub_add_cancel (by omega)]

@[expose] public def table : ℕ → ℕ → ℂ
  | 0 => fun _ ↦ 0
  | n+1 => fun j ↦ if j = 0 then 1 else
    -(∑ i ∈ Finset.range j, table n i * Q (j-i))/(j:ℂ)

public lemma stable (e : ∀ n, Q n = ∑ u, G u^n) (h : i < n) (b : i ≤ Fintype.card ι) :
    table Q n i = (monicPart G).coeff (Fintype.card ι-i) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    simp only [table]
    split_ifs with d
    · rw [d,Nat.sub_zero,← size G,coeff_natDegree,monic G]
    rw [div_eq_iff (by exact_mod_cast d)]
    have q : (∑ x ∈ Finset.range i, table Q n x * Q (i-x)) =
        -(i:ℂ)*(monicPart G).coeff (Fintype.card ι-i) := by
      rw [newton G b]
      exact Finset.sum_congr rfl fun x u ↦ by
        have t := Finset.mem_range.mp u
        rw [e,ih (by omega) (by omega)]
    rw [q]
    ring

@[expose] public def recover (D : ℕ) : ℂ[X] :=
  ∑ i ∈ Finset.range (D+1), C (table Q (D+1) (D-i))*X^i

public theorem recover_eq (e : ∀ n, Q n = ∑ u, G u^n) :
    recover Q (Fintype.card ι) = monicPart G := by
  rw [recover]
  conv_rhs => rw [as_sum_range_C_mul_X_pow (monicPart G),size]
  refine Finset.sum_congr rfl fun i h ↦ ?_
  have t := Finset.mem_range.mp h
  rw [stable G Q e (by omega) (by omega),Nat.sub_sub_self (by omega)]

end TracePair.Moving

end
end MandelbrotArea.Periods.RadialSum
