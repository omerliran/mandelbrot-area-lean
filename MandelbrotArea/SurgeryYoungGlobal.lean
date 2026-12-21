module

public import MandelbrotArea.SurgeryYoungMajor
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
# Uniform propagation across intervals of arbitrary size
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

public theorem chain (U : Gauge J n τ) (F : Field A₁ J n η) (h : Euler A₁ Z n)
    (t : 0 ≤ K) (q : J 0 n ≤ K) (l : 0 ≤ τ)
    (p : 0 ≤ η) (s : 0 ≤ C) (r : 2*τ^2*C+4 ≤ C)
    (a : i ≤ j) (b : j ≤ n) (d : C*J i j*τ^m ≤ 1)
    (w : gain K m*(‖Z i‖+η) ≤ 1) :
    ‖Z j‖+η ≤ gain K m*(‖Z i‖+η) := by
  induction m generalizing i j with
  | zero =>
    rw [pow_zero,mul_one] at d
    exact small U F h p s r a b d w
  | succ m ih =>
    have L := zero_le_one.trans (gain_ge t m)
    have M : 0 ≤ ‖Z i‖+η := by positivity
    rcases a.eq_or_lt with z|z
    · subst j
      exact le_mul_of_one_le_left M (gain_ge t _)
    obtain ⟨k,y,x,f,g⟩ := U.split _ _ z b
    obtain ⟨e,_,V⟩ := factor t M w
    have W := ih y (x.le.trans b) (reduce s l d f) e
    have Q := (single U F h p q (x.trans_le b) (W.trans e)).trans
      (mul_le_mul_of_nonneg_left W (by positivity : 0 ≤ 1+K))
    have T := mul_le_mul_of_nonneg_left Q L
    rw [gain,mul_assoc,mul_assoc]
    exact (ih x b (reduce s l d g) (T.trans V)).trans T
end Young

end
end MandelbrotArea.Periods.Surgery
