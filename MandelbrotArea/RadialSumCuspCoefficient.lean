module

public import MandelbrotArea.RadialSumCuspPair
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
# The bounded analytic remainder at the first branch point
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

public lemma load_eq (t : q.Prime) (h : x ∈ Ioo 0 1) :
    HasSum (fun m ↦ (x^2)^m * load q m) (combined q x) := by
  let G := fun p : ℕ × ℕ ↦ (x^2)^p.2 * bill q p.1 p.2
  have y (j : ℕ) : HasSum (fun m ↦ G (j,m)) (amount q j * mode q x j) := by
    exact ((mode_series t h j).hasSum.mul_left _).congr_fun fun m ↦ by
      dsimp [G,bill]
      ring
  have a : Summable G := by
    rw [summable_prod_of_nonneg (fun p ↦
      show 0 ≤ G p from mul_nonneg (by positivity) (bill_nonneg _ _ _))]
    exact ⟨fun j ↦ (y j).summable,(weighted_sum t h).summable.congr fun j ↦ (y j).tsum_eq.symm⟩
  have b := a.prod_symm.hasSum
  rw [show (∑' p : ℕ × ℕ, G p.swap) = ∑' p, G p from (Equiv.prodComm ℕ ℕ).tsum_eq _,
    (a.hasSum.prod_fiberwise y).unique (weighted_sum t h)] at b
  exact b.prod_fiberwise fun m ↦ (load_sum q m).mul_left _

@[expose] public def rest (q : ℕ) (x : ℝ) :=
  ∑' m, (x^2)^m * (remainder q m).re

public lemma rest_bound (q m : ℕ) (h : x ∈ Ioo 0 1) :
    ‖(x^2)^m * (remainder q m).re‖ ≤ ‖remainder q m‖ := by
  rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (x^2)^m)]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (sq_nonneg _) (pow_le_one₀ h.1.le h.2.le))).trans
    (Complex.abs_re_le_norm _)

public lemma rest_sum (t : q.Prime) (h : x ∈ Ioo 0 1) :
    HasSum (fun m ↦ (x^2)^m * (remainder q m).re) (rest q x) :=
  (Summable.of_norm_bounded (remainder_summable t).norm (fun m ↦ rest_bound q m h)).hasSum

public lemma left : ∀ᶠ x : ℝ in 𝓝[<] 1, x ∈ Ioo 0 1 := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with x a b
  exact ⟨b,a⟩

public theorem rest_limit (t : q.Prime) : Tendsto (rest q) (𝓝[<] 1) (𝓝 (rest q 1)) := by
  refine tendsto_tsum_of_dominated_convergence (f:=fun x m ↦ (x^2)^m*(remainder q m).re)
    (remainder_summable t).norm (fun m ↦ ?_) (left.mono fun _ h m ↦ rest_bound q m h)
  exact (show ContinuousAt (fun x : ℝ ↦ (x^2)^m*(remainder q m).re) 1
    by fun_prop).continuousWithinAt

public lemma within_level (t : q.Prime) (h : x ∈ Ioo 0 1) :
    level q * x^2 ∈ Ico 0 (level q) :=
  ⟨mul_nonneg (level_pos t.pos).le (sq_nonneg _),
    mul_lt_of_lt_one_right (level_pos t.pos) (pow_lt_one₀ h.1.le h.2 (by decide))⟩

public theorem coefficient_eq (t : q.Prime) (h : x ∈ Ioo 0 1) :
    (Deform.transform q (↑(level q*x^2):ℂ)).re =
      normal q * (π * combined q x - rest q x) := by
  have a := (((load_eq t h).mul_left π).sub (rest_sum t h)).mul_left (normal q)
  refine (real_series t (within_level t h)).unique (a.congr_fun fun m ↦ ?_)
  rw [sliceAt,mul_div_cancel_left₀ _ (level_pos t.pos).ne']
  ring

public lemma mean_combined (t : q.Prime) (h : x ∈ Ioo 0 1) :
    combined q x ≤ (∑' n : ℕ, (1:ℝ)/(n:ℝ)^2) * total q x := by
  refine hasSum_le (fun n ↦ ?_) (combined_sum t h) (squares.hasSum.mul_right _)
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (stride_nonneg _ _ _)).trans
    (weight_upper t h n)

public theorem total_limit (t : q.Prime) :
    Tendsto (total q) (𝓝[<] 1) atTop := by
  have i : Tendsto (fun x : ℝ ↦ level q*x^2) (𝓝[<] 1) (𝓝[<] (level q)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,left.mono fun _ h ↦ (within_level t h).2⟩
    simpa [ContinuousWithinAt] using (show ContinuousAt (fun x : ℝ ↦ level q*x^2) 1 by fun_prop).continuousWithinAt
      (s:=Iio 1)
  have a := ((blowup t).comp i).atTop_div_const (normal_pos t.pos)
  have b := (a.atTop_add (rest_limit t)).atTop_div_const Real.pi_pos
  have c : 0 < ∑' n : ℕ, (1:ℝ)/(n:ℝ)^2 := by
    exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/(↑(1:ℕ):ℝ)^2)
      (squares.le_tsum 1 (fun _ _ ↦ by positivity))
  refine tendsto_atTop_mono' _ ?_ (b.atTop_div_const c)
  filter_upwards [left] with x h
  simp only [comp_apply,coefficient_eq t h,mul_div_cancel_left₀ _ (normal_pos t.pos).ne',
    sub_add_cancel,mul_div_cancel_left₀ _ Real.pi_pos.ne']
  exact (div_le_iff₀' c).mpr (mean_combined t h)

end TracePair.Cusp

end
end MandelbrotArea.Periods.RadialSum
