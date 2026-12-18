module

public import MandelbrotArea.RadialSumExteriorBound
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
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# The period multiplier resolvent at a pair of independent coordinates
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Exterior

open Susceptibility
open Lauricella (K)

open scoped Classical

public lemma chart_bound (U : ↑components) (l : ‖w‖ ≤ 1) : ‖extended U w‖ ≤ 2 := by
  rcases l.eq_or_lt with a|a
  · exact Spectrum.disk_bound U a
  exact critical_bound (component_sub U (Spectrum.inside U a)) 0

@[expose] public def entry (c : ℂ) (U : ↑components) (w : ℂ) :=
  (c-extended U w)⁻¹ * deriv (extended U) w

@[expose] public def block (p : ℕ) (c w : ℂ) :=
  ∑ U ∈ Collar.block p, entry c U w

@[expose] public def resolvent (p : ℕ) (c w : ℂ) :=
  ∑ z ∈ exactPoints c p, (mulAt c z p-w)⁻¹

public lemma chart_analytic (a : 2 < ‖c‖) (U : ↑components) :
    AnalyticOnNhd ℂ (entry c U) (closedBall 0 1) := by
  intro w e
  have l := mem_closedBall_zero_iff.mp e
  have d : c ≠ extended U w := fun t ↦ a.not_ge (by rw [t]; exact chart_bound U l)
  have y := at_circle U l
  exact ((analyticAt_const.fun_sub y).fun_inv (sub_ne_zero.mpr d)).fun_mul y.deriv

public lemma series (a : 2 < ‖c‖) (U : ↑components) (l : ‖w‖ ≤ 1) :
    HasSum (fun k ↦ coeff (entry c U) k * w^k) (entry c U w) := by
  obtain ⟨δ,t,b⟩ := (isCompact_closedBall (0:ℂ) 1).exists_thickening_subset_open
    (isOpen_analyticAt ℂ (entry c U)) (fun z e ↦ chart_analytic a U z e)
  rw [thickening_closedBall t zero_le_one] at b
  have g : AnalyticOnNhd ℂ (entry c U) (ball 0 (δ+1)) := fun _ e ↦ b e
  refine (Complex.hasSum_taylorSeries_on_ball g.differentiableOn
    (mem_ball_zero_iff.mpr (l.trans_lt (lt_add_of_pos_left _ t)))).congr_fun fun i ↦ ?_
  simp only [coeff,sub_zero,smul_eq_mul]
  ring

public lemma exact_entry (h : Repelling c) (t : 0 < p) (k : ℕ) :
    exactPower p (k+1) c = ↑p * ∑ U ∈ Collar.block p, coeff (entry c U) k := by
  rw [exactPower,exact_trace h t,Means.centers_eq,Finset.sum_image Tip.inject_central.injOn]
  congr 1
  refine Finset.sum_congr rfl fun U _ ↦ coeff_congr ?_ k
  filter_upwards [Tip.near_center U,(Tip.near_center U).deriv] with w b l
  rw [entry,b,l]

public lemma geometric (a : ‖w‖ < ‖z‖) :
    HasSum (fun k : ℕ ↦ z⁻¹^(k+1)*w^k) (z-w)⁻¹ := by
  have t : 0 < ‖z‖ := (norm_nonneg _).trans_lt a
  have h : z ≠ 0 := norm_pos_iff.mp t
  have y : ‖w/z‖ < 1 := by rw [norm_div]; exact (div_lt_one t).mpr a
  have r := (hasSum_geometric_of_norm_lt_one y).mul_left z⁻¹
  rw [← mul_inv,show z*(1-w/z) = z-w by field_simp] at r
  exact r.congr_fun fun k ↦ by rw [pow_succ',div_eq_mul_inv,mul_pow]; ring

public theorem resolvent_series (h : Repelling c) (t : 0 < p) (l : ‖w‖ ≤ 1) :
    HasSum (fun k : ℕ ↦ exactPower p (k+1) c * w^k) (resolvent p c w) := by
  have f (z : ℂ) (e : z ∈ exactPoints c p) :=
    geometric (l.trans_lt (repels h t (exact_fixed e)))
  exact (hasSum_sum f).congr_fun fun _ ↦ by rw [exactPower,Finset.sum_mul]

public theorem block_eq (a : 2 < ‖c‖) (h : Repelling c) (t : 0 < p) (l : ‖w‖ ≤ 1) :
    (p:ℂ)*block p c w = resolvent p c w := by
  have y := (hasSum_sum (s:=Collar.block p) (fun U _ ↦ series a U l)).mul_left (p:ℂ)
  refine y.unique ((resolvent_series h t l).congr_fun fun k ↦ ?_)
  rw [exact_entry h t,mul_assoc,Finset.sum_mul]

public lemma radius (a : 2 < ‖c‖) : ∃ B : ℝ, 1 < B ∧ ‖c‖ = B*(B+1) := by
  let d := Real.sqrt (1+4*‖c‖)
  have y : d^2 = 1+4*‖c‖ := Real.sq_sqrt (by positivity)
  have b : 0 ≤ d := Real.sqrt_nonneg _
  exact ⟨(d-1)/2,by nlinarith,by nlinarith⟩

public theorem repels_all (a : 2 < ‖c‖) : Repelling c := by
  obtain ⟨B,b,h⟩ := radius a
  exact repelling b h

public theorem formula (a : 2 < ‖c‖) (t : 0 < p) (l : ‖w‖ ≤ 1) :
    block p c w = resolvent p c w / p := by
  rw [← block_eq a (repels_all a) t l,mul_div_cancel_left₀ _ (by exact_mod_cast t.ne')]

public theorem geometric_bound (b : 1 < B) (h : ‖c‖ = B*(B+1)) (t : 0 < p) (l : ‖w‖ ≤ 1) :
    ‖resolvent p c w‖ ≤ 2 * B⁻¹^p := by
  have a : 0 < B := by linarith
  have d : 0 < (2*B)^p := by positivity
  have r : 2 ≤ (2*B)^p := le_trans (by linarith : 2 ≤ 2*B)
    (le_self_pow₀ (by linarith) t.ne')
  have u : (exactPoints c p).card ≤ 2^p :=
    (Finset.card_le_card (show exactPoints c p ⊆ fixed c p from
      fun _ e ↦ exact_fixed e)).trans (card_max c t)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _z ∈ exactPoints c p, 2/(2*B)^p := by
      refine Finset.sum_le_sum fun z m ↦ ?_
      have e := multiplier b h t ((fixed_iff t).mp (exact_fixed m))
      have i := norm_sub_norm_le (mulAt c z p) w
      rw [norm_inv,← one_div]
      exact (div_le_div_iff₀ (by linarith) d).mpr (by linarith)
    _ ≤ 2^p * (2/(2*B)^p) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast u) (by positivity)
    _ = _ := by rw [mul_pow,inv_pow]; field_simp

end TracePair.Exterior

end
end MandelbrotArea.Periods.RadialSum
