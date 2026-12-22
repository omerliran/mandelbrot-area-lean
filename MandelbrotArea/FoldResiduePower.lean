module

public import MandelbrotArea.FoldResiduePeriod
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
# Hölder continuity of the inverse is sufficient
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace FoldResidue
variable {c x y z w : ℂ} {n i j k l m q p : ℕ} {R B A δ ε C L K d s : ℝ}
  {f F : ℂ → ℂ} {V H : ↑components}

open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
open Finset (range)
variable {a b v u t r : ℝ} {N M₀ H₀ : ℕ} {f₀ : ℕ → ℝ}
open OrbitFold
variable {U V₀ U' V' : Set ℂ} {q' : ℕ}

/-- Hölder control of the inverse, in integral powers, on the whole
closed orbit. This includes injectivity of the forward map there. -/
@[expose] public def Reverse (c : ℂ) (k : ℕ) (r : ℝ) :=
  ∀ x ∈ orbitSet c, ∀ y ∈ orbitSet c,
    r*(dist x y)^(k+1) ≤ dist (quad c x) (quad c y)

public lemma factor (c x y : ℂ) :
    dist (quad c x) (quad c y) = dist x y*‖x+y‖ := by
  rw [dist_eq_norm,dist_eq_norm,← norm_mul]
  unfold quad
  congr 1
  ring

public theorem Reverse.separated (h : Reverse c k r) (a : 0 < r) (s : InfiniteReturns c) :
    Separated c (k+1) (min r ((1:ℝ)/2^k)/2) := by
  intro i j E
  let x := critical i c
  let y := critical j c
  have P : ‖x‖ ≤ 2 := critical_bound s.exceptional_mem.1 i
  have b : min r ((1:ℝ)/2^k) ≤ r := min_le_left _ _
  have o := min_le_right r ((1:ℝ)/2^k)
  change _ * ‖x‖^(k+1) ≤ ‖x+y‖
  rw [pow_succ]
  by_cases e : ‖x‖ ≤ dist x y
  · have F := h x (start_mem c i) y (start_mem c j)
    rw [factor,pow_succ,← mul_assoc,mul_comm (dist x y)] at F
    have u : 0 < dist x y := (norm_pos_iff.mpr (s.no_center i)).trans_le e
    apply le_trans _ (le_of_mul_le_mul_right F u)
    calc
      _ = (min r ((1:ℝ)/2^k)*(‖x‖/2))*‖x‖^k := by ring
      _ ≤ r*(dist x y)^k := mul_le_mul
        ((mul_le_of_le_one_right (by positivity) (by linarith only [P])).trans b)
        (pow_le_pow_left₀ (norm_nonneg _) e k) (by positivity) a.le
  have w := norm_add_le (x-y) (x+y)
  rw [show x-y+(x+y)=2*x by ring,norm_mul,Complex.norm_ofNat,← dist_eq_norm] at w
  have v : min r ((1:ℝ)/2^k)*‖x‖^k ≤ 1 :=
    (mul_le_mul o (pow_le_pow_left₀ (norm_nonneg _) P k)
      (by positivity) (by positivity)).trans_eq (one_div_mul_cancel (by positivity))
  linarith only [mul_le_mul_of_nonneg_right v (norm_nonneg x),w,not_le.mp e,norm_nonneg x]
end FoldResidue
end
end MandelbrotArea.Periods
