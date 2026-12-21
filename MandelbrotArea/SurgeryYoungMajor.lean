module

public import MandelbrotArea.SurgeryYoungSmall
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
/-!
# A bound depending on the subdivision depth
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Visits Renorm.Expansion Renorm.Envelope
namespace Young

variable {c x y z w v a b g d u : ℂ} {n i j k m q : ℕ}
  {r R t s L C P M B A ε δ σ : ℝ} {V : ↑components}
  {X Y Z G D E : ℕ → ℂ} {I : Finset ℕ}
variable {F : ℂ → ℂ}
variable {η τ H K T μ α β ρ : ℝ}
variable {A₁ : ℕ → ℂ → ℂ} {J : ℕ → ℕ → ℝ}

@[expose] public def gain (K : ℝ) : ℕ → ℝ
  | 0 => 2
  | m+1 => gain K m * ((1+K)*gain K m)

public lemma gain_ge (t : 0 ≤ K) (m : ℕ) : 1 ≤ gain K m := by
  induction m with
  | zero => norm_num [gain]
  | succ m ih =>
    exact one_le_mul_of_one_le_of_one_le ih
      (one_le_mul_of_one_le_of_one_le (by linarith only [t]) ih)

public lemma factor (t : 0 ≤ K) (p : 0 ≤ M) (w : gain K (m+1)*M ≤ 1) :
    gain K m*M ≤ 1 ∧ (1+K)*(gain K m*M) ≤ 1 ∧
    gain K m*((1+K)*(gain K m*M)) ≤ 1 := by
  have y := gain_ge t m
  have l := one_pos.trans_le y
  rw [gain,mul_assoc,mul_assoc] at w
  have v := (le_mul_of_one_le_left (by positivity) y).trans w
  exact ⟨(le_mul_of_one_le_left (by positivity) (show 1 ≤ 1+K by linarith)).trans v,v,w⟩

public lemma reduce (s : 0 ≤ C) (k : 0 ≤ τ)
    (h : C*R*τ^(m+1) ≤ 1) (r : L ≤ τ*R) :
    C*L*τ^m ≤ 1 := by
  rw [pow_succ] at h
  linarith only [h,mul_le_mul_of_nonneg_right r (show 0 ≤ C*τ^m by positivity)]
end Young

end
end MandelbrotArea.Periods.Surgery
