module

public import MandelbrotArea.RadialSumQuadraticFilter
public import MandelbrotArea.RadialSumCharacters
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
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Ordinary and first Fourier moments for every discount exponent
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

namespace Quadratic
open scoped Classical
variable {s₁ s₂ : ℕ} {x₀ y₀ : ℂ}

public lemma discount_sum (h : 3 ≤ p) :
    HasSum (discount p) (mass p) := by
  have e : 1 < p := by omega
  suffices r : HasSum (fun w : Turn ↦ discount p w * 1) (mass p) by simpa using r
  apply power_filter (F:=fun _ ↦ 1) e (by simp)
  refine ((zeta_sum (show 1 < p-1 by omega)).sub (zeta_sum e)).congr_fun ?_
  intro q
  rcases q.eq_zero_or_pos with rfl|b
  · simp [zero_pow (show p ≠ 0 by omega),zero_pow (show p-1 ≠ 0 by omega)]
  have t := sum_turns b (fun _ ↦ 1)
  rw [Finset.sum_const (s:=Finset.range q),Finset.card_range,nsmul_eq_mul,mul_one] at t
  have u : (∑ _w ∈ nontrivial q, (1:ℝ)) = q - 1 := by linarith
  have a : (q:ℝ)^p = (q:ℝ)^(p-1)*q := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [u,a]
  field_simp

private lemma circle_sum (h : 0 < q) (c : ℂ) :
    ∑ w ∈ nontrivial q, (‖w*c‖+(w*c).re) =
      ((q:ℝ)-1)*‖c‖+((if 1=q then (1:ℝ) else 0)-1)*c.re := by
  have t := sum_turns h (fun w ↦ ‖w*c‖+(w*c).re)
  simp only [one_mul] at t
  conv_rhs at t =>
    simp only [norm_mul,fun i ↦ unit h i,one_mul,Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Complex.re_sum,← Finset.sum_mul]
  rcases eq_or_lt_of_le (show 1 ≤ q from h) with y|y
  · subst q
    rw [Finset.sum_range_one,pow_zero,one_mul,Nat.cast_one,one_mul] at t
    rw [ite_eq_left rfl,Nat.cast_one]
    linarith
  rw [rotor_sum y,zero_mul,Complex.zero_re] at t
  rw [ite_eq_right y.ne]
  linarith

public theorem angle_sum (h : 3 ≤ p) (c : ℂ) :
    HasSum (fun w : Turn ↦ discount p w*(w.val*c).re) (cosine p*c.re) := by
  have e : 1 < p := by omega
  have y := (zeta_sum (show 1 < p-1 by omega)).sub (zeta_sum e)
  have u := (hasSum_ite_eq (1:ℕ) (1:ℝ)).sub (zeta_sum e)
  have v : HasSum (fun w : Turn ↦ discount p w*(‖w.val*c‖+(w.val*c).re))
      (((zeta (p-1)-zeta p)*‖c‖+(1-zeta p)*c.re)/zeta p) := by
    apply power_filter (F:=fun w ↦ ‖w*c‖+(w*c).re) e
    · intro w
      linarith only [(abs_le.mp (Complex.abs_re_le_norm (w*c))).1]
    refine ((y.mul_right ‖c‖).add (u.mul_right c.re)).congr_fun ?_
    intro q
    rcases q.eq_zero_or_pos with rfl|b
    · simp [zero_pow (show p ≠ 0 by omega),zero_pow (show p-1 ≠ 0 by omega)]
    rw [circle_sum b]
    by_cases t : 1=q
    · subst q; simp
    have a : (q:ℝ)^p = (q:ℝ)^(p-1)*q := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    simp only [t,Ne.symm t,ite_false,a]
    field_simp
    ring
  have g := v.sub ((discount_sum h).mul_right ‖c‖)
  have a : ((zeta (p-1)-zeta p)*‖c‖+(1-zeta p)*c.re)/zeta p - mass p * ‖c‖ =
      cosine p*c.re := by
    have d := zeta_pos e
    unfold mass cosine
    field_simp
    ring
  rw [a] at g
  refine g.congr_fun fun w ↦ ?_
  rw [norm_mul,unit_norm,one_mul]
  ring

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
