module

public import MandelbrotArea.RadialSumCandidateTableEvaluation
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
# A circle bound from the reversed conjugate polynomial
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Four.Table

open MandelbrotArea.Periods.RadialSum.Candidate.Grid
open Ops

variable {α : Type} [Ops α] {E : α → ℂ} {xs ys : List α} {p q : G}

@[expose] public def mirror (p : G) : G := ⟨p.x,-p.y⟩
@[expose] public def adj (A : List G) : List G := (A.map mirror).reverse

public lemma number_conj (p : G) : number (mirror p) = conj (number p) := by
  apply Complex.ext <;> simp [number,mirror]

omit [Ops α] in
public lemma eval_append (E : α → ℂ) (z : ℂ) (xs ys : List α) :
    eval E z (xs++ys) = eval E z xs + z^xs.length*eval E z ys := by
  induction xs with
  | nil => simp [eval]
  | cons a xs ih =>
    rw [List.cons_append,eval,eval,List.length_cons,ih,pow_succ]
    ring

public lemma adj_circle (p : ‖z‖ = 1) (A : List G) :
    z*eval number z (adj A) = z^A.length*conj (eval number z A) := by
  have h : z*conj z = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,p];norm_num
  induction A with
  | nil => simp [adj,eval]
  | cons a A ih =>
    have u : adj (a::A) = adj A ++ [mirror a] := by simp [adj]
    rw [u,eval_append,show (adj A).length = A.length by simp [adj],
      eval,eval,number_conj,eval,List.length_cons,map_add,map_mul,pow_succ]
    linear_combination ih - z^A.length*conj (eval number z A)*h

public lemma circle (p : ‖z‖ = 1) (A : List G) :
    ‖eval number z A‖^2 ≤ (Ops.weight (conv A (adj A)) : ℝ) := by
  have e := congrArg norm (adj_circle p A)
  rw [norm_mul,norm_mul,norm_pow,p,one_pow,one_mul,one_mul,Complex.norm_conj] at e
  have t := (integer.disk p.le).bound (conv A (adj A))
  rwa [integer.prod,norm_mul,e,← pow_two] at t

public lemma disk (A : List G) (p : ‖z‖ ≤ 1)
    (t : 0 ≤ x) (q : (Ops.weight (conv A (adj A)):ℝ) ≤ x^2) :
    ‖eval number z A‖ ≤ x := by
  have D : Differentiable ℂ (fun w ↦ eval number w A) := by
    clear q
    induction A with
    | nil => exact differentiable_const _
    | cons a A ih => exact (differentiable_const _).add (differentiable_id.mul ih)
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball D.diffContOnCl
    (fun w m ↦ ?_) (z:=z) (by rwa [closure_ball _ one_ne_zero,mem_closedBall_zero_iff])
  rw [frontier_ball _ one_ne_zero,mem_sphere_zero_iff_norm] at m
  exact le_of_sq_le_sq ((circle m A).trans q) t

end Candidate.Four.Table

end
end MandelbrotArea.Periods.RadialSum
