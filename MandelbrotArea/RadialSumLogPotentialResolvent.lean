module

public import MandelbrotArea.RadialSumLogPotentialCore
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
# The complete potential coefficient and the critical derivative determinant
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

open Gap

public theorem coefficient (h : legal z) (n : ℕ) :
    (n+1:ℂ)*sumAt z (n+1) = (n+1:ℂ)*coeff (potential z) (n+1) +
      (1-(2:ℂ)⁻¹^(n+1)-Gap.combined n z)*z⁻¹^(n+1) := by
  obtain ⟨M⟩ := has_motion (show 0 < n+1 by omega)
  have b := legal_ne h
  let D := 1-(2:ℂ)⁻¹^(n+1)-Gap.combined n z
  have e : divided z (Gap.combined n) =ᶠ[𝓝 0] fun c ↦
      -pole z c * M.reciprocal 1 c + D * pole z c +
        c^(n+1)*(regular M c*pole z c) := by
    filter_upwards [M.together,Post.identity M] with c t r
    rw [divided,show Gap.combined n c = _ from eq_sub_of_add_eq' (t.symm.trans r)]
    unfold D pole
    ring
  have p := pole_analytic b
  have t : AnalyticAt ℂ (fun c ↦ -pole z c * M.reciprocal 1 c) 0 :=
    p.fun_neg.fun_mul (M.reciprocal_analytic 1 (one_phase _ M.pos))
  have u := (regular_analytic M).fun_mul p
  have v : AnalyticAt ℂ (fun c ↦ c^(n+1)*(regular M c*pole z c)) 0 :=
    (analyticAt_id.fun_pow _).fun_mul u
  rw [← trace_coeff h,coeff_congr e,coeff_add (t.fun_add (analyticAt_const.fun_mul p)) v,
    coeff_add t (analyticAt_const.fun_mul p),Reversion.scale p,pole_coeff b,coeff_shift u,
    ite_eq_right (by omega : ¬ n+1 ≤ n),add_zero,analytic_part M b]

public lemma avoids (h : legal z) (n : ℕ) : z ∉ candidates n := by
  intro e
  obtain ⟨i,_,r⟩ := candidate_iff.mp e
  exact h ⟨z,i,r⟩ rfl

public lemma regular_one (h : legal z) (u : z ≠ 1/4) : allowed 1 z := by
  intro d v
  rw [Nat.eq_one_of_dvd_one v]
  rintro (a|a)
  · obtain ⟨w,b,t⟩ := (equation_iff one_pos).mp a
    have g : w^2+z = w := b
    have j : 2*w*1 = 1 := t
    apply u
    linear_combination g - w/2*j + j/4
  exact avoids h _ a

public theorem critical_formula (d : legal z) (h : a^2+z=a) (e : a ≠ 1-a) (n : ℕ) :
    Gap.combined n z = Susceptibility.trace (n+1) z - (2*a)⁻¹^(n+1) - (2*(1-a))⁻¹^(n+1) := by
  have u : z ≠ 1/4 := by
    intro f
    rw [f] at h
    have k : (a-1/2)^2=0 := by linear_combination h
    exact e (by linear_combination 2 * (sub_eq_zero.mp (sq_eq_zero_iff.mp k)))
  have b := regular_kernel (regular_one d u) (one_dvd (n+1))
  rw [Nat.div_one,exactPower,fixed_points] at b
  have r : (∑ w ∈ fixed z 1, ((mulAt z w 1)⁻¹)^(n+1)) =
      (2*a)⁻¹^(n+1) + (2*(1-a))⁻¹^(n+1) := by
    rw [← exact_fixed_pair h e]
    refine Finset.sum_congr rfl fun w l ↦ ?_
    rw [fixed_weight l 1,pow_one,fixed_weight l (n+1)]
  rw [r] at b
  have f := decompose_centers (Nat.succ_pos n) (fun a ↦ kernel n a (pole z))
  rw [Nat.succ_eq_add_one,Nat.add_sub_cancel] at f
  unfold pole at f
  rw [cauchy_trace (avoids d _),f]
  simp only [Gap.combined,poleJet,pow_zero,one_mul,pole]
  rw [Finset.sum_erase_eq_sub (Nat.mem_divisors.mpr ⟨one_dvd _,Nat.succ_ne_zero n⟩)]
  linear_combination b

end Post.Potential

end LogMean

end
end MandelbrotArea.Periods.RadialSum
