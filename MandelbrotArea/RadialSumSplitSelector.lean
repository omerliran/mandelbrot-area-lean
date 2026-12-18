module

public import MandelbrotArea.RadialSumSplitNewton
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
# One rational real-root selector per period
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

@[expose] public def selector (p : ℕ) : ℚ[X] :=
  ∑ i ∈ Finset.range (degree p+1), C (rows p (degree p+1) (degree p-i))*X^i

public theorem selector_eq (p : ℕ) :
    Arithmetic.complexPoly (selector p) = polynomial p := by
  rw [selector,Arithmetic.complexPoly,Polynomial.map_sum]
  conv_rhs => rw [as_sum_range_C_mul_X_pow (polynomial p),size]
  refine Finset.sum_congr rfl fun i h ↦ ?_
  have t := Finset.mem_range.mp h
  rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X]
  change C (rows p (degree p+1) (degree p-i):ℂ)*X^i = _
  rw [stable (by omega) (by omega),Nat.sub_sub_self (by omega)]

public theorem selector_monic (p : ℕ) : (selector p).Monic :=
  monic_of_injective (algebraMap ℚ ℂ).injective (by
    rw [← Arithmetic.complexPoly,selector_eq]
    exact monic p)

public theorem selector_degree (p : ℕ) :
    (selector p).natDegree = Arithmetic.count p ^ 2 := by
  rw [← natDegree_map (algebraMap ℚ ℂ),← Arithmetic.complexPoly,selector_eq,size,degree]

@[expose] public def select (p : ℕ) := ((selector p).map (algebraMap ℚ ℝ)).roots.toFinset

public theorem list_iff (p : ℕ) (z : ℂ) :
    (polynomial p).eval z = 0 ↔ ∃ u : Pair p, z = point u := by
  rw [polynomial,Lagrange.eval_nodal,Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ,true_and,sub_eq_zero]

public theorem select_iff (p : ℕ) (x : ℝ) :
    x ∈ select p ↔ ∃ u : Node p, x = realPoint u := by
  rw [select,Multiset.mem_toFinset,mem_roots ((selector_monic p).map _).ne_zero,IsRoot,
    ← map_eq_zero_iff Complex.ofRealHom Complex.ofReal_injective,← eval_map_apply,
    Polynomial.map_map,show Complex.ofRealHom.comp (algebraMap ℚ ℝ) = algebraMap ℚ ℂ from
      Subsingleton.elim _ _,← Arithmetic.complexPoly,selector_eq,list_iff]
  change (∃ u : Pair p, (x:ℂ) = point u) ↔ _
  constructor
  · rintro ⟨⟨u,v⟩,e⟩
    have b : (point (u,v)).im = 0 := by rw [← e,Complex.ofReal_im]
    rw [(real_iff _ _).mp b] at e
    exact ⟨u,Complex.ofReal_injective (by rw [cast_realPoint,e])⟩
  rintro ⟨u,rfl⟩
  exact ⟨_,cast_realPoint u⟩

public theorem points (p : ℕ) :
    select p = Finset.univ.image (realPoint (p:=p)) := by
  ext x
  rw [select_iff,Finset.mem_image]
  simp only [Finset.mem_univ,true_and,eq_comm (a:=x)]

public theorem select_card (p : ℕ) : (select p).card = Arithmetic.count p := by
  rw [points,Finset.card_image_of_injective _ (real_inj p),Finset.card_univ,Arithmetic.count_eq]

end TracePair.Split

end
end MandelbrotArea.Periods.RadialSum
