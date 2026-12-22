module

public import MandelbrotArea.OrbitFoldRadius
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
# Follow one later return back through a record
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace OrbitFold
variable {c x y z w : ℂ} {n i j k l m q p : ℕ} {R B A δ ε C L K d s : ℝ}
  {f F : ℂ → ℂ} {V H : ↑components}

open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
open Finset (range)
variable {a b v u t r : ℝ} {N M₀ H₀ : ℕ} {f₀ : ℕ → ℝ}

/-- Only pairs close one step later need to be tested. -/
@[expose] public def Safe (c : ℂ) (k : ℕ) (δ u R : ℝ) (i N l : ℕ) :=
  ∀ j m : ℕ, j+(m+1)=N →
    dist (critical (i+j+1) c) (critical (i+j+1+l) c)*(u^(k+1))^m ≤ R →
    δ*‖critical (i+j) c‖^k ≤ ‖critical (i+j) c+critical (i+j+l) c‖

namespace Control

variable (ctl : Control c k δ B a u v R)
include ctl

public lemma backward (h : RecordAt (score c a i) (n+m)) (b : Safe c k δ u R i (n+m) l)
    (d' : dist (critical (i+(n+m)) c) (critical (i+(n+m)+l) c) ≤ R) :
    dist (critical (i+n) c) (critical (i+n+l) c)*‖dyn c (i+(n+m))‖ ≤
      v^m*R*‖dyn c (i+n)‖ := by
  induction m generalizing n with
  | zero =>
    rw [pow_zero,one_mul]
    exact mul_le_mul_of_nonneg_right d' (norm_nonneg _)
  | succ m ih =>
    have E : n+(m+1)=n+1+m := by omega
    have H := h
    rw [E] at H b d'
    have IH := ih H b d'
    have P := ctl.shorten H dist_nonneg IH
    rw [← Nat.add_assoc i n 1] at P IH
    have T := ctl.recover h (b n m E P) P
    have f := norm_pos_iff.mpr (ctl.returns.no_center (i+n))
    have V := zero_lt_one.trans ctl.loss
    apply le_of_mul_le_mul_left _ (mul_pos zero_lt_two f)
    rw [E]
    calc
      _ ≤ v*‖critical (i+n) c+critical (i+n+l) c‖*(_*_) :=
        mul_le_mul_of_nonneg_right T (by positivity)
      _ = v*(dist (critical (i+n+1) c) (critical (i+n+1+l) c)*‖dyn c (i+(n+1+m))‖) := by
        rw [step_eq];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left IH V.le
      _ = _ := by rw [next,pow_succ];ring

end Control
end OrbitFold
end
end MandelbrotArea.Periods
