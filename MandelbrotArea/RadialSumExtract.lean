module

public import MandelbrotArea.RadialSumFourier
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

/-!
# Recovering every radial limit from one sequence of algebraic observations
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Spectrum

@[expose] public def factor : ℂ := (↑(2 * Real.log 16 / π) : ℂ)

public lemma factor_ne : factor ≠ 0 := by
  have a : 0 < Real.log 16 := Real.log_pos (by norm_num)
  exact Complex.ofReal_ne_zero.mpr (by positivity)

public lemma approximation :
    Tendsto (fun m ↦ (difference m:ℂ) - factor * (result m:ℂ)) atTop (𝓝 0) := by
  have y := Complex.continuous_ofReal.continuousAt.tendsto.comp compare_squares
  rw [Complex.ofReal_zero] at y
  apply y.congr'
  filter_upwards [eventually_gt_atTop 0] with m h
  simp only [Function.comp_apply,Complex.ofReal_sub,Complex.ofReal_mul,
    result,ite_eq_right h.ne',factor]

@[expose] public def tone (j : ℕ) (w : ℂ) := (intensity w:ℂ) * w^j

public lemma tone_off (j : ℕ) (w : ℂ) (v : ‖w‖ ≠ 1) : tone j w = 0 := by
  simp [tone,intensity,fun p ↦ grain_circle p w v]

public theorem tone_signal (j : ℕ) : Signal (fun w ↦ factor * tone j w) := by
  constructor
  · have t := intensity_summable.norm.mul_left ‖factor‖
    apply t.congr
    intro w
    by_cases e : ‖w‖ = 1
    · simp [tone,e]
    · have v : intensity w = 0 := by simp [intensity,fun p ↦ grain_circle p w e]
      simp [tone,v]
  · exact fun w v ↦ by rw [tone_off j w v,mul_zero]

public lemma tone_eq (j n : ℕ) :
    signal (fun w ↦ factor * tone j w) n = factor * (result (n+j):ℂ) := by
  rw [signal,← expansion,← tsum_mul_left]
  refine tsum_congr fun w ↦ ?_
  rw [tone,pow_add]
  ring

public theorem coefficient (a : ‖w‖ = 1) (j : ℕ) :
    Tendsto (listen (fun n ↦ (difference (n+j):ℂ)) w) atTop
      (𝓝 (factor * (intensity w:ℂ) * w^j)) := by
  have b : Tendsto (fun n ↦ n+j) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_add_right n j) tendsto_id
  have h := listen_zero (approximation.comp b) a
  have t := h.add ((tone_signal j).extract a)
  rw [zero_add,tone,← mul_assoc] at t
  apply t.congr
  intro n
  simp only [listen,Function.comp_apply,sub_mul,Finset.sum_sub_distrib,tone_eq,
    ← add_div,sub_add_cancel]

public theorem listen_limit (a : ‖w‖ = 1) :
    Tendsto (listen (fun n ↦ (difference n:ℂ)) w) atTop
      (𝓝 (factor * (intensity w:ℂ))) := by
  simpa using coefficient a 0

/-- Recover a single scaled radial limit by two ordinary Cesàro means of the
same real-algebraic data that give the whole unweighted sum. -/
public theorem all_radii (a : ‖w‖ = 1) :
    Tendsto (fun n ↦ ((π:ℂ) / Real.log 16) *
      (listen (fun i ↦ (difference i:ℂ)) w n - listen (fun i ↦ (difference i:ℂ)) (w^2) n))
      atTop (𝓝 (scaledRadial w)) := by
  have t := ((listen_limit a).sub
    (listen_limit (show ‖w^2‖ = 1 by rw [norm_pow,a,one_pow]))).const_mul
    ((π:ℂ) / Real.log 16)
  have z : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have e : (π:ℂ) / Real.log 16 * factor = 2 := by
    rw [factor,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
    field_simp
    exact div_self (Complex.ofReal_ne_zero.mpr z.ne')
  rw [mul_sub,← mul_assoc,← mul_assoc,e] at t
  rw [radial a,Complex.ofReal_sub,show ∀ a b : ℂ, -2*(a-b)=2*b-2*a by intros; ring]
  exact t

end Spectrum

end
end MandelbrotArea.Periods.RadialSum
