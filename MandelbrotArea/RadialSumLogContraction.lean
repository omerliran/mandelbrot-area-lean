module

public import MandelbrotArea.RadialSumLogSchur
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
# Schur multiplication contracts every decreasingly weighted initial segment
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

namespace Schur

variable (r : ℕ → ℝ)

@[expose] public def energy (n : ℕ) (g : ℂ → ℂ) :=
  ∑ i ∈ Finset.range n, r i * ‖coeff g i‖^2

public lemma weighted_balance (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (a : ℂ) (n : ℕ) :
    energy r n (fun w ↦ f w + (-a)*g w) - energy r n (fun w ↦ g w + (-conj a)*f w) =
      (1-‖a‖^2)*(energy r n f - energy r n g) := by
  unfold energy
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_add hf (analyticAt_const.fun_mul hg), Reversion.scale hg,
    coeff_add hg (analyticAt_const.fun_mul hf),Reversion.scale hf,neg_mul,neg_mul,
    ← sub_eq_add_neg,← sub_eq_add_neg, ← mul_sub, balance,← mul_sub,mul_left_comm]

public lemma shift (h : AnalyticAt ℂ g 0) (t : Antitone r) :
    energy r (n+1) (fun w ↦ w*g w) ≤ energy r n g := by
  rw [energy,energy,Finset.sum_range_succ',Reversion.zero,zero_mul,norm_zero,
    zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Reversion.shift h]
  exact mul_le_mul_of_nonneg_right (t (Nat.le_succ _)) (sq_nonneg _)

public lemma energy_congr (h : f =ᶠ[𝓝 0] g) : energy r n f = energy r n g :=
  Finset.sum_congr rfl (fun i _ ↦ by rw [coeff_congr h])

public theorem contract (t : Antitone r) (u : ∀ i, 0 ≤ r i) (h : Schur f)
    (d : AnalyticAt ℂ g 0) (n : ℕ) : energy r n (fun w ↦ f w*g w) ≤ energy r n g := by
  induction n generalizing f g with
  | zero => simp [energy]
  | succ n ih =>
    by_cases b : ‖f 0‖ < 1
    · have c := h.next_schur b
      let y := fun w ↦ g w + (-conj (f 0))*(f w*g w)
      have e : AnalyticAt ℂ y 0 := d.fun_add (analyticAt_const.fun_mul (h.an.fun_mul d))
      have i := ih c e
      have j : energy r (n+1) (fun w ↦ f w*g w + -(f 0)*g w) ≤ energy r (n+1) y := by
        rw [energy_congr r (h.recurrence b g)]
        apply (shift r (c.an.fun_mul e) t).trans
        apply i.trans
        rw [energy,energy,Finset.sum_range_succ]
        exact le_add_of_nonneg_right (mul_nonneg (u _) (sq_nonneg _))
      have k := sub_nonpos.mpr j
      unfold y at k
      rw [weighted_balance r (h.an.fun_mul d) d] at k
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_right k (by nlinarith [norm_nonneg (f 0)]))
    · have l := h.bound 0 (mem_ball_self one_pos)
      have b' := le_of_not_gt b
      unfold energy
      refine Finset.sum_le_sum fun i _ ↦ le_of_eq ?_
      have e : (fun z ↦ f z*g z) =ᶠ[𝓝 0] fun z ↦ f 0*g z := by
        filter_upwards [h.boundary b'] with w y
        exact congrArg (fun z ↦ z*g w) y
      rw [coeff_congr e,Reversion.scale d,norm_mul,l.antisymm b',one_mul]

end Schur

end LogMean

end
end MandelbrotArea.Periods.RadialSum
