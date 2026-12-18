module

public import MandelbrotArea.RadialSumProjectCount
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
# All real roots of the minimal recurrence and their grouping
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Project

open Susceptibility
open Lauricella (K)

open Polynomial
open scoped Classical

@[expose] public def realZeros (P : ℂ[X]) :=
  P.roots.toFinset.filter (fun z ↦ z.im = 0)

@[expose] public def realRow (p : ℕ) := (Split.select p).image Complex.ofReal

public theorem realRow_iff : z ∈ realRow p ↔ ∃ u : Node p, z = (Split.realPoint u:ℂ) := by
  rw [realRow,Finset.mem_image]
  constructor
  · rintro ⟨x,h,rfl⟩
    obtain ⟨u,rfl⟩ := (Split.select_iff _ _).mp h
    exact ⟨u,rfl⟩
  rintro ⟨u,rfl⟩
  exact ⟨_,(Split.select_iff _ _).mpr ⟨u,rfl⟩,rfl⟩

@[expose] public def tag (u : Node p) : Label := (central u.val,central (Split.flip p u).val)

public lemma tag_eq (u : Node p) : (Split.realPoint u:ℂ) = site (tag u) :=
  Split.cast_realPoint _

public theorem separate (s : Finset ℕ) : (s : Set ℕ).PairwiseDisjoint realRow := by
  intro i _ j _ h
  apply Finset.disjoint_left.mpr
  intro z d e
  obtain ⟨u,rfl⟩ := realRow_iff.mp d
  obtain ⟨v,l⟩ := realRow_iff.mp e
  rw [tag_eq,tag_eq] at l
  have f : central u.val = central v.val := congrArg Prod.fst (site_inj l)
  exact h ((order u).symm.trans (f ▸ order v))

public lemma asNode (u : ↑centers) : ∃ (p : ℕ) (v : Node p), u = central v.val := by
  refine ⟨period (componentOf u),⟨componentOf u,Collar.mem_block.mpr rfl⟩,?_⟩
  exact center_bijection.1 (central_spec _).symm

public lemma conjugate (u : ↑centers) : conj u.val ∈ centers := by
  obtain ⟨p,v,rfl⟩ := asNode u
  have h : (central (Split.flip p v).val).val = conj (central v.val).val :=
    Split.flip_coordinate v
  rw [← h]
  exact (central _).property

public theorem zeros (n : ℕ) :
    realZeros (minimal n) = (n+1).divisors.biUnion realRow := by
  ext z
  rw [realZeros,Finset.mem_filter,sites,Finset.mem_biUnion]
  constructor
  · rintro ⟨h,e⟩
    obtain ⟨⟨u,v⟩,w,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨p,U,rfl⟩ := asNode u
    have d := root_iff.mp (Finset.mem_product.mp w).1
    rw [order] at d
    refine ⟨p,Nat.mem_divisors.mpr ⟨d,Nat.succ_ne_zero _⟩,realRow_iff.mpr ⟨U,?_⟩⟩
    change (Split.project (central U.val).val v.val).im = 0 at e
    rw [← Complex.conj_eq_iff_im,Split.reflect] at e
    have f := (Split.distinguish (conjugate v) (conjugate _) (central U.val).property
      v.property e).2
    rw [tag_eq,site,tag]
    change Split.project (central U.val).val v.val =
      Split.project (central U.val).val (central (Split.flip p U).val).val
    rw [← f]
    exact congrArg _ (Split.flip_coordinate U).symm
  rintro ⟨p,h,e⟩
  obtain ⟨u,rfl⟩ := realRow_iff.mp e
  rw [← sites]
  exact ⟨tagged (Nat.mem_divisors.mp h).1 u,Complex.ofReal_im _⟩

end TracePair.Project

end
end MandelbrotArea.Periods.RadialSum
