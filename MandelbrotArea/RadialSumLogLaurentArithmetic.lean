module

public import MandelbrotArea.RadialSumLogLaurentRationalJet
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
# The analytic coefficients of the finite recursion are rational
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

namespace Post.Laurent

public theorem rational_root : RationalJet root := by
  refine ⟨analytic_root,fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [Reversion.zero,root_zero]
      exact Q.one_mem
    | succ n =>
      have d : root =ᶠ[𝓝 0] fun c ↦ 1 + c*(root c*root c) := by
        filter_upwards [equation] with c t
        rw [← sq]
        exact t
      have b := analytic_root.fun_mul analytic_root
      rw [coeff_congr d,coeff_add analyticAt_const
        (show AnalyticAt ℂ (fun c ↦ c*(root c*root c)) 0 from analyticAt_id.fun_mul b),
        Gap.const_coeff,zero_add,Reversion.shift b,coeff_mul analytic_root analytic_root]
      exact Q.sum_mem fun i t ↦ Q.mul_mem (ih _ (Finset.mem_range.mp t)) (ih _ (by omega))

public lemma rational_pos (n : ℕ) : RationalJet (fun c ↦ pos c n) := by
  induction n with
  | zero => exact RationalJet.const Q.zero_mem
  | succ n ih => exact (RationalJet.const Q.one_mem).add (RationalJet.input.mul (ih.pow 2))

public theorem rational_sequence (n : ℕ) : RationalJet (sequence n) := by
  induction n with
  | zero => exact RationalJet.const Q.one_mem
  | succ n ih =>
    exact ih.mul (((rational_root.add (rational_pos n)).pow 2).div
      ((RationalJet.const q_two).mul (rational_pos (n+1))) (by rw [origin_pos]; norm_num))

public theorem rational_core : RationalJet core := by
  refine ⟨core_analytic,fun n ↦ ?_⟩
  cases n with
  | zero =>
    rw [Reversion.zero,core_zero]
    exact Q.one_mem
  | succ n =>
    have q := core_power_coeff 1 n
    rw [show corePower 1 = core from funext core_one] at q
    rw [(eq_div_iff (Inverted.number n)).mpr ((mul_comm _ _).trans q)]
    exact Q.div_mem (Q.mul_mem (Q.pow_mem (Q.inv_mem q_two) _) (q_nat _))
      (Q.add_mem (q_nat n) Q.one_mem)

public theorem rational_main (m : ℕ) : RationalJet (main m) := by
  have e : main m = fun z ↦ (-1) * ((core z)⁻¹)^(m+1)/(m+1:ℂ) := by
    funext z
    rw [main,Inverted.primitive,neg_one_mul]
  rw [e]
  exact ((RationalJet.const (Q.neg_mem Q.one_mem)).mul
    ((rational_core.inv (by rw [core_zero]; exact one_ne_zero)).pow _)).div
      (RationalJet.const (Q.add_mem (q_nat m) Q.one_mem)) (Inverted.number m)

public theorem rational_initial (m n : ℕ) : initial m n ∈ Q := by
  cases n with
  | zero => rw [initial]; exact (rational_sequence 0).inside _
  | succ n =>
    rw [initial]
    exact Q.sub_mem ((rational_sequence _).inside _)
      ((((RationalJet.const q_two).mul rational_root).mul (rational_sequence _)).inside _)

end Post.Laurent

end LogMean

end
end MandelbrotArea.Periods.RadialSum
