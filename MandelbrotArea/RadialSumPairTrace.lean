module

public import MandelbrotArea.RadialSumPairPrimitive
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
# Rational traces via one coefficient modulo the period polynomial
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair

open Susceptibility
open Lauricella (K)

namespace Arithmetic

open Polynomial

open scoped Classical

public abbrev coordinate (u : Node p) : ℂ := (central u.val).val

public lemma injective (p : ℕ) : Injective (coordinate (p:=p)) := fun _ _ e ↦
  mark_injective p (Subtype.ext e)

public lemma vanish (u : Node p) : aeval (coordinate u) (exactPoly p) = 0 := by
  have t := period_pos u.val
  rw [Collar.mem_block.mp u.property] at t
  cases p with
  | zero => omega
  | succ n =>
    rw [primitive_iff]
    have h := index_spec (central u.val)
    rw [mark_time,Nat.add_sub_cancel] at h
    exact h

public theorem members (p : ℕ) (a : ℂ) :
    aeval a (exactPoly p) = 0 ↔ ∃ u : Node p, coordinate u = a := by
  refine ⟨?_,by rintro ⟨u,rfl⟩; exact vanish u⟩
  cases p with
  | zero => simp [exactPoly]
  | succ n =>
    rw [primitive_iff]
    rintro ⟨e,d⟩
    let x : ↑centers := ⟨a,n,e⟩
    have b : index x = n := by
      rcases lt_trichotomy (index x) n with h|h|h
      · exact (d _ h (index_spec x).1).elim
      · exact h
      exact ((index_spec x).2 _ h e).elim
    have t := period_pos (componentOf x)
    unfold index at b
    refine ⟨⟨componentOf x,Collar.mem_block.mpr (by omega)⟩,?_⟩
    change (central (componentOf x)).val = a
    rw [center_identity]

public theorem root_list (p : ℕ) :
    (complexPoly (exactPoly p)).roots = (Finset.univ : Finset (Node p)).val.map coordinate := by
  refine ((simple p).ext (Multiset.Nodup.map (injective p) Finset.univ.nodup)).mpr ?_
  intro a
  rw [mem_roots_iff (monic p),members,Multiset.mem_map]
  simp only [Finset.mem_val,Finset.mem_univ,true_and]

public theorem nodal (p : ℕ) :
    complexPoly (exactPoly p) = Lagrange.nodal (Finset.univ : Finset (Node p)) coordinate := by
  rw [complexPoly,(IsAlgClosed.splits _).eq_prod_roots_of_monic ((monic p).map (algebraMap ℚ ℂ))]
  change ((complexPoly (exactPoly p)).roots.map _).prod = _
  rw [root_list,Multiset.map_map]
  rfl

@[expose] public def count (p : ℕ) := (exactPoly p).natDegree

public theorem count_eq (p : ℕ) : count p = Fintype.card (Node p) := by
  rw [count,← natDegree_map (algebraMap ℚ ℂ),← complexPoly,nodal,Lagrange.natDegree_nodal,
    Finset.card_univ]

@[expose] public def residue (p : ℕ) (A : ℚ[X]) :=
  (derivative (exactPoly p)*A % exactPoly p).coeff (count p - 1)

public lemma eval_mod (A : ℚ[X]) (u : Node p) :
    aeval (coordinate u) (A % exactPoly p) = aeval (coordinate u) A := by
  have h := congrArg (aeval (coordinate u)) (EuclideanDomain.mod_add_div A (exactPoly p))
  rwa [map_add,map_mul,vanish,zero_mul,add_zero] at h

public lemma slope_exact (u : Node p) :
    aeval (coordinate u) (derivative (exactPoly p)) =
      ∏ t ∈ Finset.univ.erase u, (coordinate u - coordinate t) := by
  rw [aeval_def,← eval_map,← derivative_map,← complexPoly,nodal,
    Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ u),Lagrange.eval_nodal]

public lemma slope_exact_ne (u : Node p) :
    aeval (coordinate u) (derivative (exactPoly p)) ≠ 0 := by
  rw [slope_exact]
  exact Finset.prod_ne_zero_iff.mpr fun t h ↦ sub_ne_zero.mpr fun e ↦
    (Finset.mem_erase.mp h).1 (injective p e.symm)

/-- Rational evaluation of all power traces, with no root choices. -/
public theorem trace (p : ℕ) (A : ℚ[X]) :
    (residue p A : ℂ) = ∑ u : Node p, aeval (coordinate u) A := by
  let B := derivative (exactPoly p)*A % exactPoly p
  have h : (complexPoly B).degree < (Finset.univ : Finset (Node p)).card := by
    rw [complexPoly,degree_map,Finset.card_univ,← count_eq,count,
      ← degree_eq_natDegree (monic p).ne_zero]
    exact degree_mod_lt _ (monic p).ne_zero
  change algebraMap ℚ ℂ (B.coeff (count p - 1)) = _
  rw [← coeff_map,← complexPoly,count_eq,← Finset.card_univ,
    Lagrange.coeff_eq_sum (injective p).injOn h]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [complexPoly,eval_map,← aeval_def,← slope_exact,div_eq_iff (slope_exact_ne u)]
  unfold B
  rw [eval_mod,map_mul,mul_comm]

end Arithmetic

end TracePair

end
end MandelbrotArea.Periods.RadialSum
