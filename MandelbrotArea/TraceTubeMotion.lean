module

public import MandelbrotArea.TraceTubePhase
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

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

import Ray.Misc.Complex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Decomposing the parameter derivative at an arbitrary stopping time
-/

open Set Filter Metric MeasureTheory
open scoped ENNReal
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

public lemma split (c z : ℂ) (m i : ℕ) :
    mulAt c z (m+i) = mulAt c ((quad c)^[m] z) i * mulAt c z m ∧
    response c z (m+i) = response c ((quad c)^[m] z) i +
      mulAt c ((quad c)^[m] z) i * response c z m := by
  induction i with
  | zero => simp [mulAt,orbit,response_zero]
  | succ i ih =>
    rw [← Nat.add_assoc,mulAt_step,mulAt_step _ _ i,response_step,response_step _ _ i,
      ih.1,ih.2,point,point,← iterate_add_apply,Nat.add_comm i m]
    constructor <;> ring

public lemma clear_derivative (s : NoShort c n) (e : Confined c z n)
    (p : 0 < a) (b : a ≤ 1) (h : Clear c z n a) : 0 < ‖mulAt c z n‖ :=
  pos_of_mul_pos_right ((sq_pos_of_pos p).trans_le (before s e p b h)) (budget_pos n).le

public theorem response_ratio (s : NoShort c n) (e : Confined c z n)
    (p : 0 < a) (b : a ≤ 1) (h : Clear c z n a) :
    response c z n / mulAt c z n =
      ∑ i ∈ Finset.range n, (mulAt c z (i+1))⁻¹ := by
  induction n with
  | zero => simp [response_zero]
  | succ n ih =>
    have u : n ≤ n+1 := Nat.le_succ _
    have A := s.weaken u
    have P := e.shorten u
    have v : Clear c z n a := fun i l ↦ h _ (by omega)
    have g := norm_pos_iff.mp (clear_derivative s e p b h)
    have y := norm_pos_iff.mp (clear_derivative A P p b v)
    rw [Finset.sum_range_succ,← ih A P v,response_step,add_div,one_div]
    congr 1
    rw [mulAt_step,point] at g ⊢
    exact mul_div_mul_left _ _ (left_ne_zero_of_mul g)
end Tube

end
end MandelbrotArea.Periods.Backward
