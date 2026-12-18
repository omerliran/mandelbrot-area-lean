module

public import MandelbrotArea.RadialSumSplitQuadratic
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
# The real projections are exactly the conjugate pairs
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

open Arithmetic (coordinate)
open scoped Classical

public abbrev Pair (p : ℕ) := Node p × Node p

@[expose] public def point (w : Pair p) := project (coordinate w.1) (coordinate w.2)

public lemma injective (p : ℕ) : Injective (point (p:=p)) := by
  intro u v e
  have d (u : Node p) : coordinate u ∈ centers := (central u.val).property
  obtain ⟨b,c⟩ := distinguish (d u.1) (d u.2) (d v.1) (d v.2) e
  exact Prod.ext (Arithmetic.injective p b) (Arithmetic.injective p c)

@[expose] public def flip (p : ℕ) := action ((starRingEnd ℂ).comp basePlace) p

public lemma flip_coordinate (u : Node p) : coordinate (flip p u) = conj (coordinate u) :=
  (imageOf_eq ((starRingEnd ℂ).comp basePlace) u).symm

public lemma flip_column (u : Node p) (k : ℕ) : column k (flip p u) = conj (column k u) := by
  rw [flip,← map_value,← value_eq]
  rfl

public lemma flip_twice (u : Node p) : flip p (flip p u) = u := by
  apply Arithmetic.injective p
  rw [flip_coordinate,flip_coordinate,starRingEnd_apply,starRingEnd_apply,star_star]

public theorem real_iff (u v : Node p) : (point (u,v)).im = 0 ↔ v = flip p u := by
  have h : conj (point (u,v)) = point (flip p v,flip p u) := by
    change conj (project (coordinate u) (coordinate v)) =
      project (coordinate (flip p v)) (coordinate (flip p u))
    rw [reflect,flip_coordinate,flip_coordinate]
  rw [← Complex.conj_eq_iff_im,h,(injective p).eq_iff]
  exact ⟨fun a ↦ (congrArg Prod.snd a).symm,by rintro rfl; rw [flip_twice]⟩

@[expose] public def realPoint (u : Node p) := (point (u,flip p u)).re

public lemma cast_realPoint (u : Node p) :
    (realPoint u:ℂ) = point (u,flip p u) :=
  Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr ((real_iff _ _).mpr rfl))

public theorem real_inj (p : ℕ) : Injective (realPoint (p:=p)) := by
  intro u v e
  have t := congrArg Complex.ofReal e
  rw [cast_realPoint,cast_realPoint] at t
  exact congrArg Prod.fst (injective p t)

end TracePair.Split

end
end MandelbrotArea.Periods.RadialSum
