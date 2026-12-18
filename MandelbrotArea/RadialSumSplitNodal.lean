module

public import MandelbrotArea.RadialSumSplitPowers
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
# Coefficient identities for the polynomial of projected centers
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Split

open Susceptibility
open Lauricella (K)

open scoped Classical
open Polynomial

@[expose] public def degree (p : ℕ) := Arithmetic.count p ^ 2

public lemma card_eq (p : ℕ) : Fintype.card (Pair p) = degree p := by
  rw [degree,Arithmetic.count_eq,Fintype.card_prod,sq]

@[expose] public def polynomial (p : ℕ) := Lagrange.nodal (Finset.univ : Finset (Pair p)) point

@[expose] public def other (u : Pair p) :=
  Lagrange.nodal (Finset.univ.erase u) point

public lemma monic (p : ℕ) : (polynomial p).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _

public lemma size (p : ℕ) : (polynomial p).natDegree = degree p := by
  rw [polynomial,Lagrange.natDegree_nodal,Finset.card_univ,card_eq]

public lemma smaller (u : Pair p) : (other u).natDegree < degree p := by
  rw [other,Lagrange.natDegree_nodal,← card_eq,← Finset.card_univ]
  exact Finset.card_erase_lt_of_mem (Finset.mem_univ _)

public lemma decompose (u : Pair p) :
    polynomial p = (X - C (point u)) * other u :=
  Lagrange.nodal_eq_mul_nodal_erase (Finset.mem_univ u)

public lemma divided (u : Pair p) (n : ℕ) :
    (other u).coeff n = (polynomial p).coeff (n+1) + point u * (other u).coeff (n+1) := by
  rw [decompose u,sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul,sub_add_cancel]

public lemma sum_others (p : ℕ) :
    (∑ u : Pair p, C (point u) * other u) =
      X * derivative (polynomial p) - C (degree p:ℂ) * polynomial p := by
  have e : derivative (polynomial p) = ∑ u : Pair p, other u := Lagrange.derivative_nodal
  have d : C (degree p:ℂ) * polynomial p = ∑ _u : Pair p, polynomial p := by
    rw [Finset.sum_const,Finset.card_univ,card_eq,nsmul_eq_mul,map_natCast]
  rw [e,d,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [decompose u]
  ring

public lemma derivative_coeff (P : ℂ[X]) (n : ℕ) :
    (X * derivative P).coeff n = (n:ℂ)*P.coeff n := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

public theorem weighted_others (b : n ≤ degree p) :
    ∑ u : Pair p, point u * (other u).coeff (degree p - n) =
      -(n:ℂ) * (polynomial p).coeff (degree p-n) := by
  have e := congrArg (fun P : ℂ[X] ↦ P.coeff (degree p-n)) (sum_others p)
  simp only [finsetSum_coeff,coeff_C_mul,coeff_sub,derivative_coeff,Nat.cast_sub b] at e
  rw [e]
  ring

end TracePair.Split

end
end MandelbrotArea.Periods.RadialSum
