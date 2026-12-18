module

public import MandelbrotArea.RadialSumPairAverages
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
# Odd powers of the leading trace reduce to power one
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair

open Susceptibility
open Lauricella (K)

namespace Means

open Bornology

public lemma uniform_sum {F : ℂ → ℂ → ℂ} (t : 0 < p)
    (h : Tendsto (fun o : Fiber p ↦ F (arg o) (base o)) (horizon p) (𝓝 0)) :
    Tendsto (fun c ↦ ∑ z ∈ exactPoints c p, F c z) (cobounded ℂ) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  let δ := ε / (2^p+1)
  have d : 0 < δ := by unfold δ; positivity
  have l := eventually_comap.mp ((Metric.tendsto_nhds.mp h) δ d)
  filter_upwards [l] with c v
  rw [dist_zero_right]
  refine (norm_sum_le _ _).trans_lt ?_
  calc
    _ ≤ ∑ _ ∈ exactPoints c p, δ := by
      apply Finset.sum_le_sum
      intro z u
      have w := v ⟨(c,z),exact_fixed u⟩ rfl
      rw [dist_zero_right] at w
      exact w.le
    _ ≤ 2^p * δ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      have u : exactPoints c p ⊆ fixed c p := fun _ ↦ exact_fixed
      have f := (Finset.card_le_card u).trans (card_max c t)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast f) d.le
    _ < ε := by
      have w : (2^p+1)*δ = ε := mul_div_cancel₀ ε (by positivity)
      linarith

public lemma odd_error (t : 0 < p) (e : p = 2*q) (d : ℕ) :
    Tendsto (fun o : Fiber p ↦ scaled q 1 o *
        (scaled (p*d) (2*d) o - (-4:ℂ)⁻¹^(p*d))) (horizon p) (𝓝 0) := by
  have v := (even t d).sub_const ((-4:ℂ)⁻¹^(p*d))
  rw [inv_pow,inv_pow,← pow_mul,sub_self] at v
  have y := (even t 1).mul (v.pow 2)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at y
  apply norm_sq_zero
  have a : ∀ o : Fiber p, scaled (p*1) (2*1) o = (scaled q 1 o)^2 := by
    intro o
    simp only [scaled,mul_one,pow_one,mul_pow,← pow_mul,show q*2 = p by omega]
  simpa only [norm_zero,norm_pow,norm_mul,mul_pow,a,inv_pow] using y.norm

public theorem odd_limit (t : 0 < p) (e : p = 2*q) (d : ℕ) :
    Tendsto (fun c ↦ c^(q+p*d)*exactPower p (2*d+1) c -
      c^q*exactPower p 1 c * (-4:ℂ)⁻¹^(p*d)) (cobounded ℂ) (𝓝 0) := by
  have h := uniform_sum (F:=fun c z ↦ (c^q * (mulAt c z p)⁻¹ ^ 1) *
    (c^(p*d)*(mulAt c z p)⁻¹ ^(2*d) - (-4:ℂ)⁻¹^(p*d))) t (odd_error t e d)
  refine h.congr (fun c ↦ ?_)
  rw [exactPower,exactPower,Finset.mul_sum,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ ↦ by rw [pow_add,pow_succ]; ring

public theorem wall_limit (t : 0 < p) (u : 0 < k) (v : 0 < m) (e : p*k = 2*m) :
    Tendsto (fun c ↦ c^m * exactPower p k c) (cobounded ℂ)
      (𝓝 (2*chartPower p k m)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero v.ne'
  have b := row_eq t u m
  rw [← Nat.cast_mul,e,Nat.cast_mul,Nat.cast_two,Nat.cast_succ] at b
  have y : row (p*k-1) p m = 2*chartPower p k (m+1) := by
    apply mul_left_cancel₀ (show (m+1:ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero m)
    rw [e,b]
    ring
  rw [← y]
  exact row_limit t u (by omega)

public theorem odd (t : 0 < p) (e : p = 2*q) (d : ℕ) :
    chartPower p (2*d+1) (q*(2*d+1)) =
      chartPower p 1 q * (-4:ℂ)⁻¹^(p*d) := by
  have a : 0 < q := by omega
  have l : 0 < 2*d+1 := by omega
  have b := wall_limit t l (Nat.mul_pos a l)
    (show p*(2*d+1) = 2*(q*(2*d+1)) by rw [e]; ring)
  have y := wall_limit t one_pos a (show p*1 = 2*q by omega)
  have z := odd_limit t e d
  rw [show q+p*d=q*(2*d+1) by rw [e]; ring] at z
  have r := tendsto_nhds_unique (b.sub (y.mul_const ((-4:ℂ)⁻¹^(p*d)))) z
  linear_combination r/2

end Means

end TracePair

end
end MandelbrotArea.Periods.RadialSum
