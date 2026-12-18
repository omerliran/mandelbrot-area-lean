module

public import MandelbrotArea.RadialSumCuspSeries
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
# Actual one-sided blow-up at the first contact
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Cusp

open Susceptibility Rotation Forward Transfer Deform Disk Endpoint
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s L : ℕ}

@[expose] public def sliceAt (q : ℕ) (x : ℝ) (m : ℕ) :=
  normal q * (x / level q)^m * (π * load q m - (remainder q m).re)

@[expose] public def cost (q m : ℕ) := normal q * ‖remainder q m‖

public lemma cost_sum (t : q.Prime) : Summable (cost q) :=
  (remainder_summable t).norm.mul_left _

public theorem real_series (t : q.Prime) (h : x ∈ Ico 0 (level q)) :
    HasSum (sliceAt q x) (Deform.transform q x).re := by
  have l : ‖(x:ℂ)‖ < level q := by rw [Complex.norm_real,Real.norm_of_nonneg h.1];exact h.2
  have y := (Cusp.series t l).neg
  rw [neg_neg] at y
  refine (Complex.hasSum_re y).congr_fun fun m ↦ ?_
  have a := Complex.ofReal_ne_zero.mpr (level_pos t.pos).ne'
  have f : -((x:ℂ)^m * Deform.test q (Inner.power m)) =
      (normal q:ℂ) * ((↑(x/level q):ℂ)^m) * ((π:ℂ)*load q m - remainder q m) := by
    rw [Complex.ofReal_div,div_pow]
    have b := split t m
    field_simp
    linear_combination -(x:ℂ)^m * b
  change sliceAt q x m = (-((x:ℂ)^m * Deform.test q (Inner.power m))).re
  rw [f,←Complex.ofReal_pow,←Complex.ofReal_mul,←Complex.ofReal_mul,Complex.re_ofReal_mul,
    Complex.sub_re,Complex.ofReal_re,sliceAt]

public lemma compensation (t : q.Prime) (h : x ∈ Ico 0 (level q)) (m : ℕ) :
    normal q * π * ((x / level q)^m * load q m) ≤ sliceAt q x m + cost q m := by
  have a := div_nonneg h.1 (level_pos t.pos).le
  have b := pow_le_one₀ a ((div_le_one (level_pos t.pos)).mpr h.2.le) (n:=m)
  have y := (mul_le_mul_of_nonneg_left (Complex.re_le_norm (remainder q m))
    (pow_nonneg a m)).trans (mul_le_of_le_one_left (norm_nonneg _) b)
  rw [sliceAt,cost]
  linarith only [mul_le_mul_of_nonneg_left y (normal_pos t.pos).le]

public theorem lower (t : q.Prime) (h : x ∈ Ico 0 (level q)) (S : Finset ℕ) :
    normal q * π * (∑ m ∈ S, (x / level q)^m * load q m) ≤
      (Deform.transform q x).re + ∑' m, cost q m := by
  have y := (real_series t h).add (cost_sum t).hasSum
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun m _ ↦ compensation t h m)).trans ?_
  rw [←y.tsum_eq]
  refine y.summable.sum_le_tsum S fun m _ ↦ le_trans ?_ (compensation t h m)
  have := normal_pos t.pos
  have := level_pos t.pos
  have := load_nonneg q m
  have := h.1
  positivity

public theorem blowup (t : q.Prime) :
    Tendsto (fun x : ℝ ↦ (Deform.transform q x).re) (𝓝[<] (level q)) atTop := by
  refine Filter.tendsto_atTop.2 fun B ↦ ?_
  have v := mul_pos (normal_pos t.pos) Real.pi_pos
  let D := B + ∑' m, cost q m
  have e : ∃ S : Finset ℕ, D / (normal q * π) < ∑ m ∈ S, load q m := by
    by_contra! h
    exact divergence t (summable_of_sum_le (load_nonneg q) h)
  obtain ⟨S,b⟩ := e
  let f := fun x : ℝ ↦ normal q * π * (∑ m ∈ S, (x / level q)^m * load q m)
  have a := level_pos t.pos
  have g : D < f (level q) := by
    simp only [f,div_self a.ne',one_pow,one_mul]
    exact (div_lt_iff₀' v).mp b
  have c : ContinuousAt f (level q) := by unfold f;fun_prop
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds a),
    mem_nhdsWithin_of_mem_nhds (c.tendsto.eventually_const_lt g)] with x i l u
  have z := u.trans_le (lower t (show x ∈ Ico 0 (level q) from ⟨le_of_lt l,i⟩) S)
  exact (lt_of_add_lt_add_right z).le

end TracePair.Cusp

end
end MandelbrotArea.Periods.RadialSum
