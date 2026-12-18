module

public import MandelbrotArea.RadialSumLogCommonPairEnergy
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
# A rational multiplier polynomial for every fixed-period power trace
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Moving

open Susceptibility
open Lauricella (K)

open Polynomial Arithmetic
open LogMean (analyticChart)
open LogMean.Gap (const_coeff)
open scoped Classical

@[expose] public def data (p : ℕ) : ℕ → ℕ → ℚ[X]
  | 0 => fun k ↦ if k = 0 then 1 else 0
  | j+1 => conv p (data p j) (jet p)

public theorem data_eval (u : Node p) (j k : ℕ) :
    aeval (coordinate u) (data p j k) = coeff (fun z ↦ extended u.val z ^ j) k := by
  induction j generalizing k with
  | zero =>
    simp only [pow_zero,data]
    cases k with
    | zero => simp [Reversion.zero]
    | succ k => simp [const_coeff]
  | succ j ih =>
    have v := analyticChart u.val (by simp : ‖(0:ℂ)‖ < 1)
    simp only [pow_succ,data,read_conv,Jet.conv,ih,LogMean.Common.jet_eq]
    exact (coeff_mul (v.fun_pow j) v k).symm

@[expose] public def term (p j k : ℕ) : ℚ := Arithmetic.residue p (data p j k)

public lemma term_eq (p j k : ℕ) :
    (term p j k : ℂ) = ∑ u : Node p, coeff (fun z ↦ extended u.val z ^ j) k := by
  rw [term,Arithmetic.trace]
  exact Finset.sum_congr rfl fun u _ ↦ data_eval u j k

public lemma term_trace (p j k : ℕ) : (term p j k : ℂ) = Means.chartPower p k j := by
  rw [term_eq,Means.chartPower]
  refine Finset.sum_congr rfl fun u _ ↦ coeff_congr ?_ k
  filter_upwards [Tip.near_center u.val] with z h
  rw [h]

public theorem vanishes (t : 0 < p) (b : 2*j < p*k) :
    (term p j k : ℂ) = 0 := by
  have l : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at b)
  cases j with
  | zero =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
    simp [term_eq,const_coeff]
  | succ j => exact (term_trace p _ _).trans (Means.above t l (Nat.succ_pos _) b)

public lemma near_series (U : ↑components) (l : ‖w‖ ≤ 1) :
    ∀ᶠ z in 𝓝 w, ∀ j : ℕ,
      HasSum (fun k ↦ coeff (fun u ↦ extended U u ^ j) k * z^k) (extended U z ^ j) := by
  have v : AnalyticOnNhd ℂ (extended U) (closedBall 0 1) := fun c e ↦
    at_circle U (mem_closedBall_zero_iff.mp e)
  obtain ⟨δ,t,b⟩ := (isCompact_closedBall (0:ℂ) 1).exists_thickening_subset_open
    (isOpen_analyticAt ℂ (extended U)) (fun c e ↦ v c e)
  rw [thickening_closedBall t zero_le_one] at b
  have g : AnalyticOnNhd ℂ (extended U) (ball 0 (δ+1)) := fun _ e ↦ b e
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr
    (l.trans_lt (lt_add_of_pos_left _ t)))] with z h j
  have G : AnalyticOnNhd ℂ (fun u ↦ extended U u ^ j) (ball 0 (δ+1)) :=
    fun u v ↦ (g u v).fun_pow _
  refine (Complex.hasSum_taylorSeries_on_ball G.differentiableOn h).congr_fun fun i ↦ ?_
  simp only [coeff,sub_zero,smul_eq_mul]
  ring

public lemma series (U : ↑components) (j : ℕ) (l : ‖w‖ ≤ 1) :
    HasSum (fun k ↦ coeff (fun z ↦ extended U z ^ j) k * w^k) (extended U w ^ j) := by
  exact (near_series U l).self_of_nhds j

@[expose] public def power (p j : ℕ) (w : ℂ) :=
  ∑ k ∈ Finset.range (2*j/p+1), (term p j k : ℂ) * w^k

public theorem near_power (t : 0 < p) (l : ‖w‖ ≤ 1) :
    ∀ᶠ z in 𝓝 w, ∀ j : ℕ, power p j z = ∑ u : Node p, extended u.val z ^ j := by
  filter_upwards [(Finset.eventually_all (Finset.univ : Finset (Node p))).mpr
    (fun u _ ↦ near_series u.val l)] with z h j
  have a : HasSum (fun k ↦ (term p j k : ℂ)*z^k)
      (∑ u : Node p, extended u.val z ^ j) := by
    refine (hasSum_sum (s:=Finset.univ) (fun (u : Node p) e ↦ h u e j)).congr_fun ?_
    intro k; rw [term_eq,Finset.sum_mul]
  refine HasSum.unique (hasSum_sum_of_ne_finset_zero ?_) a
  intro k b
  have v : 2*j/p < k := by simp at b; omega
  rw [vanishes t (by rw [mul_comm p k]; exact (Nat.div_lt_iff_lt_mul t).mp v),zero_mul]

public theorem power_eq (t : 0 < p) (j : ℕ) (l : ‖w‖ ≤ 1) :
    power p j w = ∑ u : Node p, extended u.val w ^ j := by
  exact (near_power t l).self_of_nhds j

end TracePair.Moving

end
end MandelbrotArea.Periods.RadialSum
