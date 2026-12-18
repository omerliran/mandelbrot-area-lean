module

public import MandelbrotArea.RadialSumLogPotentialDisk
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
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Recovering a period from the moving logarithm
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

namespace Post.Potential

open scoped Classical

public lemma monomial (p n : ℕ) :
    coeff (fun z ↦ z^p) n = if n = p then 1 else 0 := by
  rw [coeff,iteratedDeriv_fun_pow_zero]
  split_ifs with e
  · subst n
    rw [div_self (by exact_mod_cast (Nat.factorial_pos p).ne')]
  simp

public theorem lacunary (d : 0 < p) (a : AnalyticAt ℂ f 0) (n : ℕ) :
    coeff (fun z ↦ f (z^p)) n = if p ∣ n then coeff f (n/p) else 0 := by
  cases p with
  | zero => omega
  | succ p =>
    have e := Reversion.composition (A:=fun _ ↦ 1) (g:=fun z ↦ z^p)
      analyticAt_const a (analyticAt_id.fun_pow _) n
    simp only [one_mul,← pow_succ',← pow_mul,monomial] at e
    rw [e]
    have t (i : ℕ) (l : i ∈ Finset.range (n+1)) :
        n-i = p*i ↔ (p+1)*i = n := by
      rw [Nat.sub_eq_iff_eq_add (Nat.le_of_lt_succ (Finset.mem_range.mp l)),Nat.succ_mul,eq_comm]
    split_ifs with b
    · rw [Finset.sum_eq_single_of_mem (n/(p+1)) (Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_self _ _)))]
      · rw [ite_eq_left ((t _ (Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Nat.div_le_self _ _)))).mpr (Nat.mul_div_cancel' b)),mul_one]
      intro i u l
      rw [ite_eq_right (fun h ↦ l (Nat.eq_div_of_mul_eq_right d.ne' ((t i u).mp h))),mul_zero]
    refine Finset.sum_eq_zero fun i u ↦ ?_
    rw [ite_eq_right (fun h ↦ b ⟨i,((t i u).mp h).symm⟩),mul_zero]

public theorem move_coeff (h : legal z) (U : ↑components) (n : ℕ) :
    coeff (move z U) n =
      if U ∈ grid n then coeff (profile z U) (n/period U) else 0 := by
  by_cases t : 1 < period U
  · have e : move z U =ᶠ[𝓝 0] fun w ↦ profile z U (w^period U) := by
      filter_upwards [local_moved t] with w b
      rw [move,ite_eq_left t,b,profile]
    rw [coeff_congr e,lacunary (period_pos U) (profile_analytic h t)]
    by_cases a : 0 < n
    · simp only [grid_iff,t,a,true_and,and_true]
    simp [show n = 0 by omega,grid_iff,Reversion.zero,profile_zero h t]
  have m : move z U = fun _ ↦ 0 := by funext w; exact ite_eq_right t
  simp [m,t,grid_iff,coeff]

end Post.Potential

end LogMean

end
end MandelbrotArea.Periods.RadialSum
