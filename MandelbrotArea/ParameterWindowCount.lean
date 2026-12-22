module

public import MandelbrotArea.ParameterWindowLocal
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

/-!
# A linear bound on all periods in a common disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace Window
variable {c x y z w : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}

public theorem count (h : 0 < R) (u : 5*R ≤ size n x)
    (S : Finset ↑components) (b : ∀ V ∈ S, dist (mark V) x < R)
    (v : ∀ H ∈ S, period H ≤ n) : S.card ≤ 3*n+2 := by
  by_cases y : S.card ≤ 1
  · omega
  obtain ⟨H,w,t⟩ := S.exists_max_image period (Finset.card_pos.mp (by omega))
  have e := local_product h u S b w (v H w) t
  obtain ⟨V,j⟩ := Finset.card_pos.mp (show 0 < (S.erase H).card by
    rw [Finset.card_erase_of_mem w]; omega)
  obtain ⟨d,k⟩ := Finset.mem_erase.mp j
  have r : dist (mark V) (mark H) ≤ 2*R := by
    linarith only [dist_triangle_right (mark V) (mark H) x,b V k,b H w]
  have z : 1 ≤ 2*(4*R*jac H) := (apart d).trans
    ((mul_le_mul_of_nonneg_left r (mul_nonneg (by norm_num) (jac_pos H).le)).trans_eq (by ring))
  have a : (2:ℝ)^(S.erase H).card ≤ 2^(3*n+1) := by
    have f := mul_le_mul_of_nonneg_right z
      (by positivity : 0 ≤ (2:ℝ)^(S.erase H).card)
    have g : (6:ℝ)^period H ≤ (2:ℝ)^(3*n) := by
      rw [pow_mul]
      exact (pow_le_pow_right₀ (by norm_num) (v H w)).trans
        (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
    rw [pow_succ]
    linarith only [f,e,g]
  have t' := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp a
  rw [Finset.card_erase_of_mem w] at t'
  omega
end Window
end
end MandelbrotArea.Periods
