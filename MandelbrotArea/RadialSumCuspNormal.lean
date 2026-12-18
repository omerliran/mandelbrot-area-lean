module

public import MandelbrotArea.RadialSumCuspDiagonal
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
# Normalization by the single cardioid resolvent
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

public lemma simple_sum (q m : ℕ) : HasSum (fun j ↦ energy q j m) (simple q m) := by
  refine hasSum_sum_of_ne_finset_zero fun j h ↦ ?_
  have u : ¬ j ≤ m := fun e ↦ h (Finset.mem_range.mpr (Nat.lt_succ_of_le e))
  simp [energy,coin,binom,u]

public lemma simple_series (t : q.Prime) (h : x ∈ Ioo 0 1) :
    HasSum (fun m ↦ (x^2)^m * simple q m) (total q x) := by
  let G := fun p : ℕ × ℕ ↦ (x^2)^p.2 * energy q p.1 p.2
  have y (j : ℕ) : HasSum (fun m ↦ G (j,m)) (mode q x j) := (mode_series t h j).hasSum
  have a : Summable G := by
    rw [summable_prod_of_nonneg (fun p ↦
      show 0 ≤ G p from mul_nonneg (by positivity) (energy_nonneg _ _ _))]
    exact ⟨fun j ↦ (y j).summable,(total_sum t h).summable.congr fun j ↦ (y j).tsum_eq.symm⟩
  have b := a.prod_symm.hasSum
  rw [show (∑' p : ℕ × ℕ, G p.swap) = ∑' p, G p from (Equiv.prodComm ℕ ℕ).tsum_eq _,
    (a.hasSum.prod_fiberwise y).unique (total_sum t h)] at b
  exact b.prod_fiberwise fun m ↦ (simple_sum q m).mul_left _

@[expose] public def deficit (q : ℕ) (x : ℝ) :=
  ∑' m, (x^2)^m * (difference q m).re

public lemma deficit_bound (q m : ℕ) (h : x ∈ Ioo 0 1) :
    ‖(x^2)^m * (difference q m).re‖ ≤ ‖difference q m‖ := by
  rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (x^2)^m)]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (sq_nonneg _) (pow_le_one₀ h.1.le h.2.le))).trans
    (Complex.abs_re_le_norm _)

public theorem deficit_limit (t : q.Prime) : Tendsto (deficit q) (𝓝[<] 1) (𝓝 (deficit q 1)) := by
  refine tendsto_tsum_of_dominated_convergence (f:=fun x m ↦ (x^2)^m*(difference q m).re)
    (diff_sum t).norm (fun m ↦ ?_) (left.mono fun _ h m ↦ deficit_bound q m h)
  exact (show ContinuousAt (fun x : ℝ ↦ (x^2)^m*(difference q m).re) 1
    by fun_prop).continuousWithinAt

public theorem normalize (t : q.Prime) (h : x ∈ Ioo 0 1) :
    (baseKernel q (Inner.cauchy (↑(level q*x^2):ℂ))).re = π * total q x + deficit q x := by
  have a : ‖(↑(level q*x^2):ℂ)‖ < level q := by
    rw [Complex.norm_real,Real.norm_of_nonneg (within_level t h).1]
    exact (within_level t h).2
  have b := Complex.hasSum_re (kernel_series t ((within t.pos).mpr a) 1 one_pos)
  simp only [pow_one] at b
  have d : HasSum (fun m ↦ (x^2)^m * (difference q m).re) (deficit q x) :=
    (Summable.of_norm_bounded (diff_sum t).norm (fun m ↦ deficit_bound q m h)).hasSum
  refine b.unique ((((simple_series t h).mul_left π).add d).congr_fun fun m ↦ ?_)
  rw [difference,baseKernel,Complex.sub_re,←Complex.ofReal_mul,Complex.ofReal_re,
    Complex.ofReal_mul,mul_pow,mul_comm ((level q:ℂ)^m),mul_assoc,←Complex.ofReal_pow,
    Complex.re_ofReal_mul]
  ring

end TracePair.Cusp

end
end MandelbrotArea.Periods.RadialSum
