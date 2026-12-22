module

public import MandelbrotArea.ParameterWindowCompare
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Bochner.Set

import all MandelbrotArea.Rate

/-!
# A cubically summable sequence controls the logarithmic depths
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace Window
variable {c x y z w : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}

open Punctures.Contacts
open Finset (range)
variable {a b : ℕ → ℝ}

@[expose] public def depth (c : ℂ) (n : ℕ) := max 0 (-Real.log (proximity c (n-1)))

public lemma harmonic_log (n : ℕ) :
    Real.log ((n:ℝ)+1) ≤ ∑ i ∈ range n, 1/((i:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ]
    have h := Real.log_le_sub_one_of_pos
      (show 0 < ((n:ℝ)+1+1)/(n+1) by positivity)
    rw [Real.log_div (by positivity) (by positivity),
      add_div,div_self (by positivity)] at h
    linarith

public theorem major (p : 0 < δ) (h : ∀ i, a i ∈ Icc (0:ℝ) (1/2))
    (e : radius δ a n ≤ 9*((n:ℝ)+1)^2*proximity c (n-1)) (v : 0 < n) :
    depth c n ≤ ∑ i ∈ range n, (2*a i + (2+|Real.log 9 - Real.log δ|)/((i:ℝ)+1)) := by
  have k := Real.log_le_log (radius_bounds p h n).1 e
  have t : 0 < proximity c (n-1) := pos_of_mul_pos_right
    ((radius_bounds p h n).1.trans_le e) (by positivity)
  rw [Real.log_mul (by positivity) t.ne',Real.log_mul (by norm_num) (by positivity),
    Real.log_pow,Nat.cast_ofNat] at k
  rw [depth,Finset.sum_add_distrib,← Finset.mul_sum]
  have z := Finset.single_le_sum
    (f:=fun i : ℕ ↦ 1/((i:ℝ)+1)) (fun _ _ ↦ by positivity)
    (Finset.mem_range.mpr v)
  rw [Nat.cast_zero,zero_add,div_one] at z
  simp_rw [div_eq_mul_one_div (2+|Real.log 9 - Real.log δ|),← Finset.mul_sum]
  refine max_le (add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ ↦ (h i).1)))
    (mul_nonneg (by positivity) (zero_le_one.trans z))) ?_
  linarith only [k,harmonic_log n, radius_log p h n,le_abs_self (Real.log 9 - Real.log δ),
    mul_le_mul_of_nonneg_left z (abs_nonneg (Real.log 9 - Real.log δ))]
end Window
end
end MandelbrotArea.Periods
