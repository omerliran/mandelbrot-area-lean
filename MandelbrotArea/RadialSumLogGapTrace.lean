module

public import MandelbrotArea.RadialSumLogGapOrbit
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
# Vanishing of the first n minus one Taylor coefficients in the repelling trace
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace LogMean

open Susceptibility
open TracePair (Node)
open TracePair.Arithmetic (count)

namespace Gap

open Polynomial

public lemma coeff_fin {ι : Type} (s : Finset ι) {A : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, AnalyticAt ℂ (A i) 0) (q : ℕ) :
    coeff (fun c ↦ ∑ i ∈ s, A i c) q = ∑ i ∈ s, coeff (A i) q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    cases q with
    | zero => simp [Reversion.zero]
    | succ q => simp [const_coeff]
  | @insert x s u ih =>
    have b := fun i (e : i ∈ s) ↦ h i (Finset.mem_insert_of_mem e)
    simp only [Finset.sum_insert u,coeff_add (h x (Finset.mem_insert_self _ _))
      (Finset.analyticAt_fun_sum s b),ih b]

namespace Motion

variable (M : Motion n)

@[expose] public def part (i : ℕ) (z c : ℂ) :=
  mulAt c (M.move z c) i * z^(2^i-1)

public lemma part_analytic (i : ℕ) (h : z ∈ phases n) : AnalyticAt ℂ (M.part i z) 0 :=
  ((an_weight i _).comp (analyticAt_id.prod (M.analytic z h))).fun_mul analyticAt_const

public lemma step (i : ℕ) (z : ℂ) :
    M.part (i+1) z = fun c ↦ 2*(M.scaled i z c * M.part i z c) := by
  funext c
  have e : 2^(i+1)-1 = 2^i + (2^i-1) := by
    have := one_le_pow₀ (n:=i) (by decide : 1 ≤ (2:ℕ))
    rw [pow_succ]
    omega
  rw [part,mulAt_step,e,pow_add,scaled,part,point]
  ring

public theorem graded_part (i q : ℕ) : Graded n q (M.part i) := by
  induction i generalizing q with
  | zero =>
    apply (graded_const 1 n q).congr
    intro z _
    have d : M.part 0 z = fun _ ↦ 1 := by
      funext c
      change 1*z^(2^0-1)=1
      simp
    rw [d]
  | succ i ih =>
    have a := grade_product (fun _ h ↦ M.expansion i h) (fun _ h ↦ M.part_analytic i h)
      (fun j ↦ M.graded j i) ih q
    apply (Grade.scale a 2).congr
    intro z h
    rw [M.step,Reversion.scale ((M.expansion i h).fun_mul (M.part_analytic i h))]

@[expose] public def reciprocal (z c : ℂ) := (mulAt c (M.move z c) n)⁻¹

public lemma reciprocal_analytic (z : ℂ) (h : z ∈ phases n) :
    AnalyticAt ℂ (M.reciprocal z) 0 := by
  have d : AnalyticAt ℂ (fun c ↦ mulAt c (M.move z c) n) 0 :=
    (an_weight n _).comp (analyticAt_id.prod (M.analytic z h))
  exact d.fun_inv (by
    rw [M.initial z h,(phase_point M.pos h).2]
    exact pow_ne_zero _ (by norm_num))

public theorem reciprocal_graded (q : ℕ) : Graded n q M.reciprocal := by
  have e (z : ℂ) (h : z ∈ phases n) :
      M.part n z = fun c ↦ mulAt c (M.move z c) n := by
    funext c
    rw [part,← show modulus n = 2^n-1 from rfl,power_eq M.pos h,mul_one]
  have a := grade_inverse (fun z h ↦ M.part_analytic n h)
    (fun z h ↦ show M.part n z 0 = (2:ℂ)^n by simp only [e z h,M.initial z h,(phase_point M.pos h).2])
    (pow_ne_zero _ (by norm_num)) (M.graded_part n) q
  exact Grade.congr a fun z h ↦ by simp only [e z h]; rfl

@[expose] public def repelling (c : ℂ) := ∑ z ∈ phases n, M.reciprocal z c

public lemma repelling_analytic : AnalyticAt ℂ M.repelling 0 :=
  Finset.analyticAt_fun_sum _ M.reciprocal_analytic

public theorem trace_gap (u : 0 < q) (t : q < n) : coeff M.repelling q = 0 := by
  unfold repelling
  rw [coeff_fin _ M.reciprocal_analytic]
  exact Grade.vanishes (M.reciprocal_graded q) u t

end Motion

end Gap

end LogMean

end
end MandelbrotArea.Periods.RadialSum
