module

public import MandelbrotArea.RadialSumProjectMinimal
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
# Multiplicity recovers the Taylor order from the minimal recurrence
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

public theorem multiplicity (n : ℕ) (a : ℂ) :
    rootMultiplicity a (minimal n) =
      ∑ t ∈ pairs n, if a = site t then length n t else 0 := by
  rw [← count_roots,minimal,roots_prod _ _ (monic n).ne_zero,Multiset.count_bind,
    ← Finset.sum_eq_multiset_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [factor,roots_pow,roots_X_sub_C,Multiset.count_nsmul,Multiset.count_singleton]
  split <;> simp

public theorem count_site {t : Label} (h : t ∈ pairs n) :
    rootMultiplicity (site t) (minimal n) = length n t := by
  rw [multiplicity,Finset.sum_eq_single_of_mem _ h,ite_eq_left rfl]
  intro i _ d
  exact ite_eq_right (fun u ↦ d (site_inj u.symm))

public theorem sites (n : ℕ) : (minimal n).roots.toFinset = spectrum n := by
  ext z
  rw [Multiset.mem_toFinset,mem_roots (monic n).ne_zero,← rootMultiplicity_pos (monic n).ne_zero]
  change _ ↔ z ∈ (pairs n).image site
  constructor
  · intro d
    by_contra h
    rw [multiplicity,Finset.sum_eq_zero] at d
    · exact lt_irrefl _ d
    intro i e
    exact ite_eq_right (fun l ↦ h (Finset.mem_image.mpr ⟨i,e,l.symm⟩))
  intro h
  obtain ⟨i,t,rfl⟩ := Finset.mem_image.mp h
  rw [count_site t,length]
  exact Nat.succ_pos _

public lemma tagged (h : p ∣ n+1) (u : Node p) :
    (Split.realPoint u:ℂ) ∈ (minimal n).roots.toFinset := by
  rw [sites,Split.cast_realPoint]
  exact included (root h u) (root h (Split.flip p u))

public theorem read_order (h : p ∣ n+1) (u : Node p) :
    rootMultiplicity (Split.realPoint u:ℂ) (minimal n) + 1 = 2*((n+1)/p) := by
  rw [Split.cast_realPoint]
  let v := Split.flip p u
  let t : Label := (central u.val,central v.val)
  have l : t ∈ pairs n := Finset.mem_product.mpr ⟨root h u,root h v⟩
  change rootMultiplicity (site t) (minimal n) + 1 = _
  rw [count_site l,length]
  have e := root_positive (root h u)
  rw [order] at e
  dsimp only [t,rank]
  rw [order,order]
  omega

end TracePair.Project

end
end MandelbrotArea.Periods.RadialSum
