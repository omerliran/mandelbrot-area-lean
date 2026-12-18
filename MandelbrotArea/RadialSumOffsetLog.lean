module

public import MandelbrotArea.RadialSumOffsetFirst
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
# Logarithmic corrections at the leading diagonal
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

@[expose] public def log (z : ℂ) := Complex.log (1-branch z)

public lemma analytic_log : AnalyticOnNhd ℂ log disc :=
  fun z h ↦ (analyticAt_const.fun_sub (analytic_branch _ h)).clog (branch_slit z)

public lemma initial_log : log 0 = 0 := by simp [log,branch_zero]

public lemma branch_coeff (n : ℕ) :
    (n+1:ℂ)*coeff branch (n+1) = ((2*n).choose n:ℂ) := by
  have t : (fun z ↦ branch (z*(1-z))) =ᶠ[𝓝 0] fun z ↦ z := by
    filter_upwards [local_arg] with z h using undo h.1 h.2
  rw [Reversion.invert first_at (by norm_num) (analytic_branch _ at_zero) t,
    show 2*n=n+n by omega,← Reversion.binomial]
  apply coeff_congr
  exact Eventually.of_forall fun z ↦ by dsimp only; rw [(hasDerivAt_id' z).deriv,one_mul]

public lemma log_coeff (n : ℕ) :
    (n+1:ℂ)*coeff log (n+1) = -((2*n+1).choose n:ℂ) := by
  have t : (fun z ↦ log (z*(1-z))) =ᶠ[𝓝 0] fun z ↦ Complex.log (1-z) := by
    filter_upwards [local_arg] with z h
    change Complex.log (1-branch (arg z)) = _
    rw [undo h.1 h.2]
  have a := (first_at.fun_inv (by norm_num)).fun_pow (n+1+1)
  rw [Reversion.invert first_at (by norm_num) (analytic_log _ at_zero) t,
    show 2*n+1=n+1+n by omega,← Reversion.binomial,
    ← neg_one_mul (coeff _ _),← Reversion.scale a]
  apply coeff_congr
  filter_upwards [local_arg] with z h
  have e : 1-z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [Complex.sub_re,Complex.one_re]; linarith [h.2]))
  rw [(((hasDerivAt_id' z).const_sub 1).clog e).deriv,pow_succ _ (n+1)]
  ring

public lemma adjacent (n : ℕ) :
    ((2*n).choose n:ℂ)*(2*n+1:ℂ) = ((2*n+1).choose n:ℂ)*(n+1:ℂ) := by
  have h := Nat.choose_mul_succ_eq (2*n) n
  rw [show 2*n+1-n=n+1 by omega] at h
  exact_mod_cast h

@[expose] public def combined (z : ℂ) := 2*branch z + log z

public lemma analytic_combined : AnalyticOnNhd ℂ combined disc :=
  fun _ h ↦ (analyticAt_const.fun_mul (analytic_branch _ h)).fun_add (analytic_log _ h)

public lemma combined_coeff (n : ℕ) :
    coeff combined (n+1) = ((2*n).choose n:ℂ)/(n+1:ℂ)^2 := by
  unfold combined
  rw [coeff_add (analyticAt_const.fun_mul (analytic_branch _ at_zero)) (analytic_log _ at_zero),
    Reversion.scale (analytic_branch _ at_zero),eq_div_iff (pow_ne_zero _ (number n))]
  linear_combination 2*(n+1:ℂ)*(branch_coeff n)+(n+1:ℂ)*(log_coeff n)+adjacent n

end TracePair.Offset

end
end MandelbrotArea.Periods.RadialSum
