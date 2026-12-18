module

public import MandelbrotArea.RadialSumLogPostMark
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
# The first nonvanishing order of the repelling multiplier sum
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

namespace Post

open Gap

variable (M : Motion (n+1))

@[expose] public def regular (c : ℂ) := amplitude (n+1) c (ratioAt M c)

public lemma regular_analytic : AnalyticAt ℂ (regular M) 0 :=
  amplitude_analytic (ratio_analytic M) (n+1)

public theorem identity :
    M.repelling =ᶠ[𝓝 0] fun c ↦ (1-(2:ℂ)⁻¹^(n+1)) + c^(n+1) * regular M c := by
  have d : AnalyticAt ℂ (fun c ↦ (1-(2:ℂ)⁻¹^(n+1)) + c^(n+1) * regular M c) 0 :=
    analyticAt_const.fun_add ((analyticAt_id.fun_pow _).fun_mul (regular_analytic M))
  apply (M.repelling_analytic.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    d.continuousAt).mp
  filter_upwards [corresponds M,(marks M).filter_mono nhdsWithin_le_nhds,near_zero,
    self_mem_nhdsWithin] with c e h a b
  have z : c ≠ 0 := b
  have u : mark M c ≠ 0 := by
    intro v
    have w := h.1
    rw [v,zero_pow (by decide : 2 ≠ 0),zero_add] at w
    exact z w
  have l := log_factorization a h.1 u n
  rw [e,mark,scaled_log z (r:=ratioAt M c) h.1] at l
  rw [regular]
  linear_combination -l

public theorem after_gap (k : ℕ) :
    coeff M.repelling (k+(n+1)) = coeff (regular M) k := by
  have a : AnalyticAt ℂ (fun c ↦ c^(n+1)*regular M c) 0 :=
    (analyticAt_id.fun_pow _).fun_mul (regular_analytic M)
  rw [coeff_congr (identity M),coeff_add analyticAt_const a,
    Tip.shifted_coeff (regular_analytic M),← Nat.add_assoc,const_coeff,zero_add]

public theorem leading :
    coeff M.repelling (n+1) = (2:ℂ)^(n+1) - (3/2:ℂ)^(n+1) := by
  have h := after_gap M 0
  rw [Nat.zero_add,Reversion.zero,regular,ratio_zero,origin_amplitude] at h
  exact h

public lemma combined (j : ℕ) :
    coeff M.repelling j = coeff (M.reciprocal 1) j + coeff (Gap.combined n) j := by
  rw [coeff_congr M.together,
    coeff_add (M.reciprocal_analytic 1 (one_phase _ M.pos)) (combined_analytic n)]

public theorem wall (n : ℕ) : coeff (Gap.combined n) (n+1) =
    (2:ℂ)^(n+1) - (3/2:ℂ)^(n+1) -
      (2:ℂ)⁻¹^(n+1) * ((n+1+2*n+1).choose n : ℂ) := by
  obtain ⟨N⟩ := has_motion (Nat.succ_pos n)
  have h := N.fixed_coeff n
  have d : (n+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have t : coeff (N.reciprocal 1) (n+1) =
      (2:ℂ)⁻¹^(n+1) * ((n+1+2*n+1).choose n : ℂ) := by
    simp only [Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one] at h
    apply mul_left_cancel₀ d
    linear_combination h
  have u := combined N (n+1)
  rw [leading,t] at u
  linear_combination -u

end Post

end LogMean

end
end MandelbrotArea.Periods.RadialSum
