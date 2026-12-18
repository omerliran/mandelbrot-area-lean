module

public import MandelbrotArea.RadialSumDiskMinimum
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
# A balanced four over three hypergeometric function for the dominant inverse band
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Hyper

open Susceptibility Rotation Forward Transfer Deform Band
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s : ℕ}

@[expose] public def upper (q : ℕ) : Multiset ℂ :=
  ((q:ℂ)/2) ::ₘ ((q+1:ℂ)/2) ::ₘ ((3*q:ℂ)/2) ::ₘ {((3*q+1:ℂ)/2)}

@[expose] public def lower (q : ℕ) : Multiset ℂ :=
  (q:ℂ) ::ₘ (q+1:ℂ) ::ₘ {(2*q+1:ℂ)}

@[expose] public def number (q r : ℕ) := Complex.regularizedHGFunCoeff (upper q) (lower q) r

@[expose] public def model (q : ℕ) (z : ℂ) :=
  Complex.regularizedHGFun (upper q) (lower q) (16*z) / number q 0

public lemma lower_pos (t : 0 < q) (h : z ∈ lower q) : 0 < z.re := by
  simp only [lower,Multiset.mem_cons,Multiset.mem_singleton] at h
  rcases h with rfl|rfl|rfl <;> simp <;> positivity

public theorem zero_ne (t : 0 < q) : number q 0 ≠ 0 := by
  rw [number,Ne,Complex.regularizedHGFunCoeff_eq_zero_iff]
  rintro (⟨_,_,k,h,_⟩|⟨z,h,k,e⟩)
  · omega
  have y := lower_pos t h
  have a := congrArg Complex.re e
  simp at a
  linarith

public lemma step (t : 0 < q) (r : ℕ) :
    number q (r+1) = number q r *
      (((q:ℂ)/2+r)*((q+1)/2+r)*(3*q/2+r)*((3*q+1)/2+r) /
       (((q:ℂ)+r)*(q+1+r)*(2*q+1+r)*(r+1))) := by
  have h (z : ℂ) (e : z ∈ lower q) : z ≠ -r := by
    intro a
    have y := lower_pos t e
    rw [a,Complex.neg_re,Complex.natCast_re] at y
    linarith [Nat.cast_nonneg (α:=ℝ) r]
  rw [number,Complex.regularizedHGFunCoeff_add_one h]
  simp only [upper,lower,Multiset.map_cons,Multiset.map_singleton,Multiset.prod_cons,
    Multiset.prod_singleton]
  rw [number,upper,lower]
  ring

end TracePair.Hyper

end
end MandelbrotArea.Periods.RadialSum
