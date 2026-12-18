module

public import MandelbrotArea.RadialSumTipTrace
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
# Computing the two small-period contributions to the holomorphic trace
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Tip

open RadialSum.Affine Spectrum Susceptibility

public lemma identity (u : AnalyticOnNhd ℂ f univ)
    (h : extended U =ᶠ[𝓝 (1:ℂ)] f) : extended U =ᶠ[𝓝 (0:ℂ)] f := by
  let t := Collar.spec U
  let r := 1+Collar.width U
  have hr : 1 < r := by unfold r; linarith [t.pos]
  have a : AnalyticOnNhd ℂ (extended U) (ball (0:ℂ) r) :=
    t.analytic.mono ball_subset_closedBall
  have e := a.eqOn_of_preconnected_of_eventuallyEq (u.mono (subset_univ _))
    (convex_ball (0:ℂ) r).isPreconnected
    (mem_ball_zero_iff.mpr (show ‖(1:ℂ)‖ < r by simpa)) h
  filter_upwards [ball_mem_nhds (0:ℂ) (zero_lt_one.trans hr)] with z hz
  exact e hz

public lemma germ_var : AnalyticAt ℂ (fun z : ℂ ↦ z) 0 := analyticAt_id

public lemma linear_at (b : ℂ) (n : ℕ) : AnalyticAt ℂ (fun z ↦ (1+b*z)^n) 0 :=
  (analyticAt_const.fun_add (analyticAt_const.fun_mul analyticAt_id)).fun_pow n

public lemma linear_coeff (b : ℂ) (n k : ℕ) :
    coeff (fun z ↦ (1+b*z)^n) k = (n.choose k:ℂ)*b^k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [coeff,iteratedDeriv_const]
  | succ n ih =>
    cases k with
    | zero => simp [Reversion.zero]
    | succ k =>
      have e : (fun z ↦ (1+b*z)^(n+1)) =
          fun z ↦ (1+b*z)^n + b*(z*(1+b*z)^n) :=
        funext fun z ↦ by rw [pow_succ]; ring
      have a := linear_at b n
      rw [e,coeff_add a (analyticAt_const.fun_mul (germ_var.fun_mul a)),
        Reversion.scale (germ_var.fun_mul a),Reversion.shift a,ih,ih,
        Nat.choose_succ_succ,Nat.cast_add,pow_succ]
      ring

public lemma shifted_coeff (p : AnalyticAt ℂ f 0) (n k : ℕ) :
    coeff (fun z ↦ z^n * f z) (k+n) = coeff f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (fun z ↦ z^(n+1) * f z) = fun z ↦ z * (z^n * f z) :=
      funext fun z ↦ by rw [pow_succ',mul_assoc]
    rw [e,← Nat.add_assoc,Reversion.shift ((germ_var.fun_pow n).fun_mul p),ih]

public theorem cardioid_power (n k : ℕ) :
    coeff (fun z ↦ extended first z ^ n) (k+n) =
      (1/2:ℂ)^n * ((n.choose k:ℂ)*(-1/2:ℂ)^k) := by
  have h : AnalyticOnNhd ℂ Interior.parameter univ := by
    intro z _
    unfold Interior.parameter
    fun_prop
  have e : (fun z ↦ extended first z ^ n) =ᶠ[𝓝 (0:ℂ)]
      (fun z ↦ (1/2:ℂ)^n * (z^n * (1+(-1/2:ℂ)*z)^n)) := by
    filter_upwards [identity h (cardioid first_period norm_one)] with z hz
    rw [hz,← mul_pow,← mul_pow]
    unfold Interior.parameter
    ring
  rw [coeff_congr e,Reversion.scale ((germ_var.fun_pow n).fun_mul (linear_at _ _)),
    shifted_coeff (linear_at _ _),linear_coeff]

public lemma cardioid_probe (n : ℕ) :
    coeff (probe n (extended first)) (n+2) =
      (n+3:ℂ)*(n-1)/2^(n+3) := by
  have d := powers (germ first) (n+1) (n+2)
  have e := powers (germ first) n (n+2)
  have c := cardioid_power (n+2) 1
  have u := cardioid_power (n+1) 2
  rw [show 1 + (n+2) = n+3 by omega,Nat.choose_one_right] at c
  rw [show 2 + (n+1) = n+3 by omega,Nat.cast_choose_two] at u
  rw [c] at d
  rw [u] at e
  rw [probe_coeff (germ first)]
  push_cast at d e
  have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hm : (n:ℂ)+1+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n+1)
  rw [mul_comm] at d e
  rw [(eq_div_iff hm).mpr d,(eq_div_iff hn).mpr e]
  simp only [one_div,inv_pow,pow_add]
  field_simp
  ring

public lemma cardioid_channel (n : ℕ) :
    channel n first = ((n:ℂ)-1)/(32*8^n) := by
  rw [channel,first_period,Nat.div_one,show n+3-1 = n+2 by omega,cardioid_probe]
  have hn : (n:ℂ)+3 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n+2)
  rw [show (8:ℂ)^n = 2^n * 4^n by rw [← mul_pow]; norm_num]
  push_cast
  field_simp
  ring

public lemma two_at (h : period U = 2) :
    extended U =ᶠ[𝓝 (0:ℂ)] (fun z ↦ -1+z/4) := by
  have a : AnalyticOnNhd ℂ (fun z : ℂ ↦ -1+z/4) univ := by
    intro z _
    fun_prop
  exact identity a (period_two h norm_one)

public lemma two_probe (h : period U = 2) (n k : ℕ) :
    coeff (probe n (extended U)) k =
      ((-1:ℂ)^(n+1) * ((n+1).choose k:ℂ) + 2 * (-1:ℂ)^n * (n.choose k:ℂ)) *
        (-1/4:ℂ)^k / 4 := by
  have a : ∀ i, coeff (fun z ↦ extended U z ^ i * deriv (extended U) z) k =
      ((-1:ℂ)^i/4) * ((i.choose k:ℂ)*(-1/4:ℂ)^k) := by
    intro i
    have e : (fun z ↦ extended U z ^ i * deriv (extended U) z) =ᶠ[𝓝 (0:ℂ)]
        fun z ↦ ((-1:ℂ)^i/4) * (1+(-1/4:ℂ)*z)^i := by
      filter_upwards [two_at h,(two_at h).deriv] with z hz hd
      have d : HasDerivAt (fun z : ℂ ↦ -1+z/4) (1/4) z := by
        refine ((hasDerivAt_const z (-1:ℂ)).add ((hasDerivAt_id' z).div_const 4)).congr_deriv ?_
        ring
      rw [hz,hd,d.deriv,show -1+z/4=(-1:ℂ)*(1+(-1/4:ℂ)*z) by ring,mul_pow]
      ring
    rw [coeff_congr e,Reversion.scale (linear_at _ _),linear_coeff]
  rw [probe_coeff (germ U),a,a]
  ring

public theorem bulb_channel (h : period U = 2) (t : U ∈ families (n+3)) :
    channel n U = 0 := by
  have d := (families_iff (show 0 < n+3 by omega)).mp t
  rw [h] at d
  obtain ⟨k,l⟩ : ∃ k, n = 2*k+1 := ⟨n/2,by omega⟩
  have e : (n+3)/2-1 = k+1 := by omega
  have u : n.choose k = n.choose (k+1) := by
    simpa only [show n-(k+1) = k by omega] using Nat.choose_symm (show k+1 ≤ n by omega)
  rw [channel,h,e,two_probe h,Nat.choose_succ_succ,u,Nat.cast_add,pow_succ]
  ring

end Tip

end
end MandelbrotArea.Periods.RadialSum
