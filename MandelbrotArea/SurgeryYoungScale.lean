module

public import MandelbrotArea.SurgeryYoungPoly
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
# Two variation bounds suffice for the whole parameter disk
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

@[expose] public def scaled (X Y Z : ℕ → ℂ) (R : ℝ) (t : ℂ) :=
  driver (fun i ↦ (R:ℂ)*X i) (fun i ↦ t*Y i) (fun i ↦ (t^2/R)*Z i)

public structure Changes (X Y Z : ℕ → ℂ) (J : ℕ → ℕ → ℝ) (n : ℕ) (R L η : ℝ) : Prop where
  linear : ∀ i j, i ≤ j → j ≤ n → 2*(R*‖X j-X i‖)+L*‖Y j-Y i‖ ≤ J i j
  forcing : ∀ i j, i ≤ j → j ≤ n → (L^2/R)*‖Z j-Z i‖ ≤ η*J i j

public theorem Changes.field (h : Changes X Y Z J n R L η) (p : 0 < R) (b : ‖v‖ ≤ L) :
    Field (scaled X Y Z R v) J n η := by
  have a (i j) (q : i ≤ j) (d : j ≤ n) :
      2*‖(R:ℂ)*X j-R*X i‖+‖v*Y j-v*Y i‖ ≤ J i j := by
    rw [← mul_sub,← mul_sub,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right b (norm_nonneg _))).trans
      (h.linear _ _ q d)
  constructor
  · intro i j q d z o
    rw [scaled,step]
    apply poly_size _ _ o
    · linarith only [a i j q d,norm_nonneg ((R:ℂ)*X j-R*X i)]
    rw [← mul_sub,norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg p.le]
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) b 2) p.le) (norm_nonneg _)).trans (h.forcing _ _ q d)
  intro i j q d w z l e
  rw [scaled,step,step]
  exact poly_lip (a i j q d) _ l e
end Young

end
end MandelbrotArea.Periods.Surgery
