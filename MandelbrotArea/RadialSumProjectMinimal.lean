module

public import MandelbrotArea.RadialSumProjectAnnihilator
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
# Minimal recurrence of the projected trace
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

public abbrev Label := ↑centers × ↑centers

@[expose] public def pairs (n : ℕ) : Finset Label :=
  Susceptibility.roots n ×ˢ Susceptibility.roots n

@[expose] public def site (t : Label) := Split.project t.1.val t.2.val

public lemma site_inj : Injective site := by
  intro i j h
  have t := Split.distinguish i.1.property i.2.property j.1.property j.2.property h
  exact Prod.ext (Subtype.ext t.1) (Subtype.ext t.2)

@[expose] public def length (n : ℕ) (t : Label) := rank n t.1 + rank n t.2 + 1

@[expose] public def factor (n : ℕ) (t : Label) := (X - C (site t)) ^ length n t

@[expose] public def minimal (n : ℕ) := ∏ t ∈ pairs n, factor n t

public lemma factor_monic (n : ℕ) (t : Label) : (factor n t).Monic :=
  (monic_X_sub_C _).pow _

public lemma monic (n : ℕ) : (minimal n).Monic :=
  monic_prod_of_monic _ _ fun i _ ↦ factor_monic n i

public theorem recurrence (n : ℕ) : recurs (allPairs n) (minimal n) := by
  rw [recurs,split_pairs,map_sum]
  refine Finset.sum_eq_zero fun u h ↦ ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun v e ↦ ?_
  have t : recurs (mix (localTrace n u.val) (localTrace n v.val)) (factor n (u,v)) := by
    rw [recurs,factor,map_pow]
    exact next_zero h e
  exact t.multiple (Finset.dvd_prod_of_mem (factor n) (Finset.mem_product.mpr ⟨h,e⟩))

public theorem minimal_iff (n : ℕ) (P : ℂ[X]) :
    recurs (allPairs n) P ↔ minimal n ∣ P := by
  refine ⟨fun d ↦ ?_,(recurrence n).multiple⟩
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ h
    exact ((pairwise_coprime_X_sub_C site_inj) h).pow
  intro i l
  obtain ⟨h,e⟩ := Finset.mem_product.mp l
  have t := d.substitute (isolate n (Split.project i.1.val i.2.val))
  rw [singular h e] at t
  exact exact_dvd (next_zero h e) (last h e) t

end TracePair.Project

end
end MandelbrotArea.Periods.RadialSum
