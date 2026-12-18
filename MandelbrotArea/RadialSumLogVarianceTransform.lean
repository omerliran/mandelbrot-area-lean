module

public import MandelbrotArea.RadialSumLogVarianceCenter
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
# A contractive transform on primitive coefficients without an analyticity hypothesis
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

namespace Variance

@[expose] public def transform (f : ℂ → ℂ) (d : ℕ → ℂ) (i : ℕ) :=
  (∑ j ∈ Finset.range (i+1), (j+1:ℂ)*d j * coeff f (i-j)) / (i+1:ℂ)

public lemma transform_sub (f : ℂ → ℂ) (d e : ℕ → ℂ) (i : ℕ) :
    transform f (fun j ↦ d j - e j) i = transform f d i - transform f e i := by
  simp only [transform,mul_sub,sub_mul,Finset.sum_sub_distrib,sub_div]

@[expose] public def trunc (d : ℕ → ℂ) (n : ℕ) (w : ℂ) :=
  ∑ i ∈ Finset.range n, w^i * ((i+1:ℂ)*d i)

public lemma poly (d : ℕ → ℂ) (n : ℕ) : AnalyticAt ℂ (trunc d n) 0 :=
  Finset.analyticAt_fun_sum _ fun i _ ↦ (analyticAt_id.pow i).fun_mul analyticAt_const

public lemma monomial (a : ℂ) (i j : ℕ) :
    coeff (fun z ↦ z^j*a) i = if j = i then a else 0 := by
  rw [coeff_shift analyticAt_const]
  rcases lt_trichotomy j i with d|rfl|d
  · have p : 0 < i-j := by omega
    obtain ⟨m,h⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    rw [ite_eq_left d.le,h,Gap.const_coeff,ite_eq_right d.ne]
  · simp [Reversion.zero]
  simp [d.not_ge,d.ne']

public lemma trunc_coeff (d : ℕ → ℂ) (h : i < n) :
    coeff (trunc d n) i = (i+1:ℂ)*d i := by
  unfold trunc
  rw [Gap.coeff_fin (Finset.range n) (fun j _ ↦
    (show AnalyticAt ℂ (fun z ↦ z^j*((j+1:ℂ)*d j)) 0 from
      (analyticAt_id.pow j).fun_mul analyticAt_const))]
  simp only [monomial,Finset.sum_ite_eq',ite_eq_left (Finset.mem_range.mpr h)]

public lemma energy_eq (z : ℂ) (i : ℕ) :
    weight i * ‖(i+1:ℂ)*z‖^2 = π * ‖z‖^2 := by
  rw [weight,norm_mul,show ‖(i+1:ℂ)‖=(i+1:ℝ) by
    simpa using Complex.norm_natCast (i+1),mul_pow]
  field_simp

public lemma transform_coeff (h : AnalyticAt ℂ f 0) (d : ℕ → ℂ) (e : i < n) :
    coeff (fun w ↦ f w * trunc d n w) i = (i+1:ℂ)*transform f d i := by
  have v : (i+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  rw [show (fun w ↦ f w * trunc d n w) = fun w ↦ trunc d n w * f w by
      funext w; rw [mul_comm],coeff_mul (poly d n) h,transform,mul_div_cancel₀ _ v]
  refine Finset.sum_congr rfl fun j u ↦ ?_
  have y := Finset.mem_range.mp u
  rw [trunc_coeff d (by omega : j < n)]

public theorem transform_le (h : Schur f) (d : ℕ → ℂ) (n : ℕ) :
    ∑ i ∈ Finset.range n, ‖transform f d i‖^2 ≤ ∑ i ∈ Finset.range n, ‖d i‖^2 := by
  have b := Schur.contract weight weight_anti (fun i ↦ by unfold weight; positivity)
    h (poly d n) n
  apply le_of_mul_le_mul_left _ Real.pi_pos
  rw [Finset.mul_sum,Finset.mul_sum]
  apply le_trans _ (b.trans _)
  · exact (Finset.sum_congr rfl fun i u ↦ by
      rw [transform_coeff h.an d (Finset.mem_range.mp u),energy_eq]).le
  exact (Finset.sum_congr rfl fun i u ↦ by rw [trunc_coeff d (Finset.mem_range.mp u),energy_eq]).le

end Variance

end LogMean

end
end MandelbrotArea.Periods.RadialSum
