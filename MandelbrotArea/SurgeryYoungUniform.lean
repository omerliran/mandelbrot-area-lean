module

public import MandelbrotArea.SurgeryYoungGlobal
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
# A uniform perturbation radius independent of the horizon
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

public theorem uniform (t : 0 ≤ K) (l : 0 ≤ τ) (q : 2*τ^2 < 1)
    (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {A : ℕ → ℂ → ℂ} {J : ℕ → ℕ → ℝ} {Z : ℕ → ℂ}
      {i j n : ℕ}, Gauge J n τ → J 0 n ≤ K → Field A J n δ → Euler A Z n →
      i ≤ j → j ≤ n → ‖Z i‖ ≤ δ → ‖Z j‖ ≤ ε := by
  let C := 4/(1-2*τ^2)
  have a : 0 < C := div_pos (by norm_num) (sub_pos.mpr q)
  have b : 2*τ^2*C+4 ≤ C := by
    have z : C*(1-2*τ^2)=4 := div_mul_cancel₀ _ (sub_pos.mpr q).ne'
    linarith only [z]
  have f : τ < 1 := by nlinarith only [q]
  obtain ⟨m,d⟩ := exists_pow_lt_of_lt_one (show 0 < 1/(1+C*K) by positivity) f
  rw [lt_div_iff₀ (by positivity)] at d
  have y := one_pos.trans_le (gain_ge t m)
  let δ := min 1 ε/(2*gain K m)
  have v : 0 < δ := by unfold δ;positivity
  refine ⟨δ,v,?_⟩
  intro A J Z i j n U L F h g w x
  have s := (U.mono 0 i j n (Nat.zero_le _) g w le_rfl).trans L
  have D : C*J i j*τ^m ≤ 1 := by
    linarith only [d,pow_nonneg l m,mul_le_mul_of_nonneg_right s
      (show 0 ≤ C*τ^m by positivity)]
  have P : gain K m*(‖Z i‖+δ) ≤ min 1 ε := by
    have z : δ*(2*gain K m) = min 1 ε := div_mul_cancel₀ _ (by positivity)
    linarith only [z,mul_le_mul_of_nonneg_right x y.le]
  have k := chain U F h t L l v.le a.le b g w D (P.trans (min_le_left _ _))
  linarith only [k,P.trans (min_le_right _ _),v]
end Young

end
end MandelbrotArea.Periods.Surgery
