module

public import MandelbrotArea.RadialSumLogGapProduct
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
# Solving the cyclic equations for the graded orbit jets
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

namespace Motion

variable (M : Motion n)

/-- The j-th point divided by its value at c = 0. -/
@[expose] public def scaled (i : ℕ) (z c : ℂ) :=
  (quad c)^[i] (M.move z c) * z^(2^i)

public lemma at_zero (i : ℕ) (h : z ∈ phases n) : M.scaled i z 0 = 1 := by
  rw [scaled,M.initial z h,zero_orbit,← mul_pow,inv_mul_cancel₀ (phase_ne M.pos h),one_pow]

public lemma next (i : ℕ) (z : ℂ) :
    M.scaled (i+1) z = fun c ↦ M.scaled i z c * M.scaled i z c + c*z^(2^(i+1)) := by
  funext c
  simp only [scaled,iterate_succ_apply',quad,pow_succ (2:ℕ) i,pow_mul]
  ring

public lemma expansion (i : ℕ) (h : z ∈ phases n) : AnalyticAt ℂ (M.scaled i z) 0 := by
  induction i with
  | zero =>
    exact (M.analytic z h).fun_mul analyticAt_const
  | succ i ih =>
    rw [M.next]
    exact (ih.fun_mul ih).fun_add (analyticAt_id.fun_mul analyticAt_const)

public lemma closing (h : z ∈ phases n) : M.scaled n z =ᶠ[𝓝 0] M.scaled 0 z := by
  filter_upwards [M.periodic z h] with c u
  rw [scaled,scaled,(fixed_iff M.pos).mp u,show 2^n=modulus n+1 by
    rw [modulus,Nat.sub_add_cancel (one_le_pow₀ (by decide))],pow_succ,power_eq M.pos h]
  simp

public lemma defect (t : 0 < q) (u : ∀ j < q, ∀ i, Graded n j (M.scaled i)) (i : ℕ) :
    Grade n q (fun z ↦ coeff (M.scaled i z) q - 2^i * coeff (M.scaled 0 z) q) := by
  induction i with
  | zero => simpa only [pow_zero,one_mul,sub_self] using Grade.zero n q
  | succ i ih =>
    have e := grade_middle (fun j v ↦ u j v i) (fun j v ↦ u j v i)
    apply ((ih.scale 2).add (e.add (graded_linear (i+1) n q))).congr
    intro z h
    have b := M.expansion i h
    rw [M.next,coeff_add (b.fun_mul b) (show AnalyticAt ℂ (fun c : ℂ ↦ c*z^(2^(i+1))) 0
      from analyticAt_id.fun_mul analyticAt_const),
      product t b b,M.at_zero i h]
    ring

public theorem graded (q i : ℕ) : Graded n q (M.scaled i) := by
  induction q using Nat.strong_induction_on generalizing i with
  | h q ih =>
    rcases q with _|q
    · exact (Grade.constant n 1).congr fun z h ↦ by rw [Reversion.zero,M.at_zero _ h]
    have t := M.defect (Nat.succ_pos q) ih
    have b : Graded n (q+1) (M.scaled 0) := by
      have y : (1:ℂ) - 2^n ≠ 0 :=
        sub_ne_zero.mpr (by exact_mod_cast (one_lt_pow₀ (by decide : 1 < (2:ℕ)) M.pos.ne').ne)
      apply ((t n).scale (1-2^n)⁻¹).congr
      intro z h
      apply mul_left_cancel₀ y
      rw [coeff_congr (M.closing h),← mul_assoc,mul_inv_cancel₀ y]
      ring
    exact ((t i).add (Grade.scale b (2^i))).congr fun _ _ ↦ sub_add_cancel _ _

end Motion

end Gap

end LogMean

end
end MandelbrotArea.Periods.RadialSum
