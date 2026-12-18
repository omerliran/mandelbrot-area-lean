module

public import MandelbrotArea.RadialSumOffsetCorrections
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
# Catalan summation of every shifted binomial diagonal
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Offset

open Susceptibility
open LogMean.Post.Laurent (First Double)
open LogMean.Post
open Project (channel allPairs)

open Laurent (RationalOn Q)

public lemma branch_slit (z : ℂ) : 1-branch z ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  simp only [branch,Complex.sub_re,Complex.one_re,Complex.div_ofNat_re]
  linarith [root_nonneg z]

public lemma first_unit (z : ℂ) : 1-branch z ≠ 0 :=
  Complex.slitPlane_ne_zero (branch_slit z)

public lemma second_unit (h : z ∈ disc) : 1-2*branch z ≠ 0 := by
  rw [branch,show 1-2*((1-root z)/2) = root z by ring]
  exact root_ne h

public lemma local_arg : ∀ᶠ z in 𝓝 (0:ℂ), arg z ∈ disc ∧ z.re < 1/2 := by
  have t : Continuous arg := by unfold arg; fun_prop
  exact (t.continuousAt.eventually (isOpen_ball.eventually_mem (show arg 0 ∈ disc by
    rw [arg_zero]; exact at_zero))).and
      (Complex.continuous_re.continuousAt.eventually (gt_mem_nhds (by norm_num : (0:ℂ).re < 1/2)))

public lemma first_at : AnalyticAt ℂ (fun z : ℂ ↦ 1-z) 0 :=
  analyticAt_const.fun_sub analyticAt_id

@[expose] public def shifted (m : ℕ) (z : ℂ) := (1-branch z)⁻¹^m/(1-2*branch z)

public lemma analytic_shifted (m : ℕ) : AnalyticOnNhd ℂ (shifted m) disc := by
  intro z h
  have d := analytic_branch _ h
  exact (((analyticAt_const.fun_sub d).fun_inv (first_unit z)).fun_pow _).fun_div
    (analyticAt_const.fun_sub (analyticAt_const.fun_mul d)) (second_unit h)

public theorem shifted_coeff (m n : ℕ) :
    coeff (shifted m) n = ((2*n+m).choose n:ℂ) := by
  rw [← Reversion.change first_at (by norm_num) (analytic_shifted m _ at_zero),
    show 2*n+m=m+n+n by omega,← Reversion.binomial]
  apply coeff_congr
  filter_upwards [local_arg] with z h
  change shifted m (arg z) * (deriv arg z * (1-z)⁻¹^(n+1)) = _
  rw [shifted,undo h.1 h.2,(arg_deriv _).deriv,div_mul_eq_mul_div,
    mul_left_comm,mul_div_cancel_left₀ _ (second_ne h.2),
    ← pow_add,add_assoc]

@[expose] public def choose (i j n : ℕ) : ℚ := (2*n+(i+j)).choose (n+i)

public theorem choose_start (m : ℕ) : Closed (choose 0 m) := by
  refine ⟨shifted m,⟨analytic_shifted m,fun n ↦ ?_⟩,?_⟩
  · rw [shifted_coeff,choose,Nat.zero_add,Nat.add_zero,Rat.cast_natCast]
  have t := (RationalOn.const Q.one_mem).div rational_first (fun _ h ↦ first_ne h.2.1)
  exact transfer ((t.pow m).div rational_second (fun _ h ↦ second_ne h.2.1))
    (fun u h ↦ by rw [one_div,shifted,undo h.1 h.2.1])

public theorem choose_left (h : i ≤ j) : Closed (choose i j) := by
  refine ((choose_start (j-i)).shift i).congr fun n ↦ ?_
  rw [choose,choose,show 2*(n+i)+(0+(j-i))=2*n+(i+j) by omega,Nat.add_zero]

public theorem choose_all (i j : ℕ) : Closed (choose i j) := by
  rcases le_total i j with h|h
  · exact choose_left h
  refine (choose_left h).congr fun n ↦ ?_
  rw [choose,choose,Nat.add_comm j i]
  exact congrArg Nat.cast (Nat.choose_symm_of_eq_add (by omega))

end TracePair.Offset

end
end MandelbrotArea.Periods.RadialSum
