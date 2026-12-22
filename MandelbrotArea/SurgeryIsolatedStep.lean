module

public import MandelbrotArea.SurgeryIsolatedGrid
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

/-!
# Dyadic selection in the scale of the multiplier derivative
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace Isolated
open MeanReturn
open Real (circleAverage)
open CircuitJet
open JetCut
open scoped Classical
open CircuitRatio Univalent.Cut RadialSum.Affine.Quadratic
open scoped ComplexConjugate
variable {U V₀ : ℂ → ℝ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
@[expose] public def step (j : ℕ) : ℝ := (1/2)^j

public lemma step_pos (j : ℕ) : 0 < step j := by unfold step; positivity

public lemma step_limit : Tendsto step atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

public theorem choose (e : c ∉ attracting) (h : score c H ≤ C)
    (v : dist (central H).val c < step i) :
    ∃ j ≥ i, step j * jac H ≤ 1/40 ∧ dist c (central H).val ≤ 80*√C*step j := by
  have b := jac_pos H
  let r := 1/(40*jac H)
  have u : 0 < r := by unfold r; positivity
  have t : r < step i := lt_of_le_of_lt
    ((one_div_le_one_div_of_le (by positivity) (by linarith : 32*jac H ≤ 40*jac H)).trans
      (radius_le e H)) v
  have y : r ≤ 1 := t.le.trans (pow_le_one₀ (by norm_num) (by norm_num))
  obtain ⟨k,w,m⟩ := exists_nat_pow_near_of_lt_one u y
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  change step (k+1) < r at w
  have s : i ≤ k+1 := le_of_not_gt fun l ↦ (w.trans t).not_ge
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) l.le)
  have q : r * jac H = 1/40 := by unfold r; field_simp
  refine ⟨k+1,s,(mul_le_mul_of_nonneg_right w.le b.le).trans_eq q,?_⟩
  have d : dist c (central H).val * jac H ≤ √C := Real.le_sqrt_of_sq_le h
  have g : 1 ≤ 80 * (step (k+1)*jac H) := by
    unfold step
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_right m b.le]
  apply le_of_mul_le_mul_right _ b
  linarith [mul_le_mul_of_nonneg_left g (Real.sqrt_nonneg C)]
end Isolated

end
end MandelbrotArea.Periods.Surgery
