module

public import MandelbrotArea.RadialSumPairLift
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
# Permutations of all marked centers under field embeddings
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

public theorem rational (x : K) (h : ∀ σ : Place, σ x = basePlace x) :
    ∃ q : ℚ, basePlace x = q := by
  have e : (minpoly ℚ x).rootSet ℂ = {basePlace x} := by
    rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly]
    ext z
    exact ⟨by rintro ⟨σ,rfl⟩; exact h σ.toRingHom,
      by rintro rfl; exact ⟨K.val,rfl⟩⟩
  have a := Algebra.IsIntegral.isIntegral (R:=ℚ) x
  have c := Polynomial.card_rootSet_eq_natDegree
    (PerfectField.separable_of_irreducible (minpoly.irreducible a))
    (IsAlgClosed.splits ((minpoly ℚ x).map (algebraMap ℚ ℂ)))
  have d : Fintype.card ↥((minpoly ℚ x).rootSet ℂ) = 1 := by
    have t : basePlace x ∈ (minpoly ℚ x).rootSet ℂ := by rw [e]; exact mem_singleton _
    refine Fintype.card_eq_one_iff.mpr ⟨⟨_,t⟩,fun y ↦ Subtype.ext ?_⟩
    exact mem_singleton_iff.mp (e ▸ y.property)
  have j : (minpoly ℚ x).degree = 1 := by
    rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero a),← c,d]
    rfl
  obtain ⟨q,b⟩ := minpoly.degree_eq_one_iff.mp j
  exact ⟨q,by rw [← b]; simp⟩

public abbrev Node (p : ℕ) := ↥(Collar.block p)

@[expose] public def mark {p : ℕ} (u : Node p) : K :=
  ⟨(central u.val).val,mem_algebraicClosure_iff.mpr
    ((center_integral (index_spec (central u.val)).1).tower_top.isAlgebraic)⟩

public lemma mark_injective (p : ℕ) : Injective (mark (p:=p)) := by
  intro u v e
  exact Subtype.ext (Tip.inject_central (Subtype.ext (congrArg (fun x : K ↦ x.val) e)))

public lemma mark_time (u : Node p) : index (central u.val) = p-1 := by
  rw [index,central_spec,Collar.mem_block.mp u.property]

public theorem mark_hit (σ : Place) (u : Node p) (i : ℕ) :
    critical i (σ (mark u)) = 0 ↔ critical i (central u.val).val = 0 := by
  obtain ⟨x,e⟩ := Lift.crit (mark u) i
  dsimp only at e
  change critical i (σ (mark u)) = 0 ↔ critical i (basePlace (mark u)) = 0
  rw [← e,← e,map_eq_zero_iff σ σ.injective,map_eq_zero_iff basePlace basePlace.injective]

public theorem mark_permuted (σ : Place) (u : Node p) :
    ∃ v : Node p, σ (mark u) = (central v.val).val := by
  have s := index_spec (central u.val)
  rw [mark_time] at s
  let a : ↑centers := ⟨σ (mark u),p-1,(mark_hit σ u _).mpr s.1⟩
  have b : index a = p-1 := by
    rcases lt_trichotomy (index a) (p-1) with h|h|h
    · exact (s.2 _ h ((mark_hit σ u _).mp (index_spec a).1)).elim
    · exact h
    exact ((index_spec a).2 _ h ((mark_hit σ u _).mpr s.1)).elim
  have e : period (componentOf a) = p := by
    have t := period_pos (componentOf a)
    have v := period_pos u.val
    rw [Collar.mem_block.mp u.property] at v
    unfold index at b
    omega
  refine ⟨⟨componentOf a,Collar.mem_block.mpr e⟩,?_⟩
  change σ (mark u) = (central (componentOf a)).val
  rw [center_identity]

@[expose] public def imageOf (σ : Place) (u : Node p) : Node p := (mark_permuted σ u).choose

public lemma imageOf_eq (σ : Place) (u : Node p) :
    σ (mark u) = (central (imageOf σ u).val).val := (mark_permuted σ u).choose_spec

public lemma imageOf_inj (σ : Place) (p : ℕ) : Injective (imageOf (p:=p) σ) :=
  fun u v e ↦ mark_injective p (σ.injective (by rw [imageOf_eq,imageOf_eq,e]))

@[expose] public def action (σ : Place) (p : ℕ) : Equiv.Perm (Node p) :=
  Equiv.ofBijective _ ⟨imageOf_inj σ p,Finite.surjective_of_injective (imageOf_inj σ p)⟩

@[expose] public def value (k : ℕ) (u : Node p) : K :=
  (lifted_value (mark u) (p-1) k).choose

@[expose] public def column (k : ℕ) (u : Node p) := coefficient (central u.val) k

public lemma map_value (σ : Place) (k : ℕ) (u : Node p) :
    σ (value k u) = column k (action σ p u) := by
  change σ (value k u) = coefficient (central (imageOf σ u).val) k
  rw [value,(lifted_value _ _ _).choose_spec]
  dsimp only
  rw [imageOf_eq,← mark_time (imageOf σ u)]
  exact Jet.value_eq _ _

public lemma value_eq (k : ℕ) (u : Node p) :
    basePlace (value k u) = column k u := by
  rw [value,(lifted_value _ _ _).choose_spec,← mark_time u]
  exact Jet.value_eq _ _

public lemma conjugate (p : ℕ) :
    ∃ τ : Equiv.Perm (Node p), ∀ k u, column k (τ u) = conj (column k u) := by
  refine ⟨action ((starRingEnd ℂ).comp basePlace) p,fun k u ↦ ?_⟩
  rw [← map_value,← value_eq]
  rfl

end TracePair

end
end MandelbrotArea.Periods.RadialSum
