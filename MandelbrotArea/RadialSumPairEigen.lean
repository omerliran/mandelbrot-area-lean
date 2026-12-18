module

public import MandelbrotArea.RadialSumPairOrbit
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
# Every conjugate of a finite area sum is bounded by the physical value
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

open scoped Classical
open Polynomial

/-- A nonnegative real algebraic number represented inside the algebraic closure,
with the spectral bound at every embedding. -/
public def Dominant (x : ℝ) :=
  ∃ z : K, basePlace z = (x : ℂ) ∧ ∀ σ : Place, ‖σ z‖ ≤ x

public lemma Dominant.zero : Dominant 0 := by
  refine ⟨0,by simp,fun σ ↦ by simp⟩

public lemma Dominant.add (a : Dominant x) (b : Dominant y) : Dominant (x+y) := by
  obtain ⟨v,e,h⟩ := a
  obtain ⟨w,f,t⟩ := b
  refine ⟨v+w,by rw [map_add,e,f,Complex.ofReal_add],fun σ ↦ ?_⟩
  rw [map_add]
  exact (norm_add_le _ _).trans (add_le_add (h σ) (t σ))

public lemma Dominant.nat (a : Dominant x) (k : ℕ) : Dominant (k*x) := by
  obtain ⟨v,e,h⟩ := a
  refine ⟨k*v,by push_cast; rw [map_mul,map_natCast,e],fun σ ↦ ?_⟩
  rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (h σ) (Nat.cast_nonneg k)

public lemma Dominant.sum {I : Type} {f : I → ℝ} {s : Finset I}
    (h : ∀ i, Dominant (f i)) : Dominant (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s e ih => rw [Finset.sum_insert e]; exact (h i).add ih

public theorem Dominant.root_bound (h : Dominant x)
    (w : ℂ) (v : w ∈ (minpoly ℚ (x:ℂ)).rootSet ℂ) : ‖w‖ ≤ x := by
  obtain ⟨z,b,e⟩ := h
  have u : K.val z = (x:ℂ) := b
  rw [← u,minpoly.algHom_eq _ K.val.injective,← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly] at v
  obtain ⟨σ,rfl⟩ := v
  exact e σ.toRingHom

public theorem Dominant.algebraic (h : Dominant x) : IsAlgebraic ℚ (x:ℂ) := by
  obtain ⟨z,b,_⟩ := h
  rw [← b]
  exact mem_algebraicClosure_iff.mp z.property

public theorem column_dominant (p k : ℕ) : Dominant (size (column (p:=p) k)) := by
  obtain ⟨s,e⟩ := extremum p
  let y := pairing (value k) s
  have t (σ : Place) : σ y = pairing (column k) (action σ p * s.1,action σ p * s.2) := by
    simp only [y,pairing,map_sum,map_mul,map_value,Equiv.Perm.mul_apply]
  refine ⟨y,?_,fun σ ↦ (congrArg norm (t σ)).trans_le (pairing_le _ _)⟩
  simp only [y,pairing,map_sum,map_mul,value_eq]
  exact e k

@[expose] public def contribution (p k : ℕ) := (k:ℝ) * size (column (p:=p) k)

@[expose] public def sectionSum (s : Finset (ℕ × ℕ)) :=
  ∑ t ∈ s, contribution t.1 t.2

public theorem section_dominant (s : Finset (ℕ × ℕ)) : Dominant (sectionSum s) :=
  Dominant.sum fun i ↦ (column_dominant i.1 i.2).nat i.2

public theorem section_extreme (s : Finset (ℕ × ℕ)) :
    IsGreatest (Set.range fun z : ↥((minpoly ℚ (sectionSum s:ℂ)).rootSet ℂ) ↦ ‖z.val‖)
      (sectionSum s) := by
  have h := section_dominant s
  constructor
  · have u : (sectionSum s:ℂ) ∈ (minpoly ℚ (sectionSum s:ℂ)).rootSet ℂ :=
      mem_rootSet.mpr ⟨minpoly.ne_zero h.algebraic.isIntegral,minpoly.aeval _ _⟩
    refine ⟨⟨_,u⟩,?_⟩
    exact le_antisymm (h.root_bound _ u) (by simpa only [Complex.norm_real,Real.norm_eq_abs] using le_abs_self _)
  · rintro _ ⟨z,rfl⟩
    exact h.root_bound _ z.property

end TracePair

end
end MandelbrotArea.Periods.RadialSum
