module

public import MandelbrotArea.SurgeryRadialBound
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
# Bounded scores force arbitrarily close centers
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal ComplexConjugate

namespace MandelbrotArea.Periods.Surgery
noncomputable section

namespace Copies

variable {c x y z w v a u : ℂ} {n i j m : ℕ}
  {r R t b s τ L C P B K ε δ k : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h H : ℂ ≃ₜ ℂ} {V : ↑components}
  {D : PlaneMap}

open Complex (I)

public lemma scores_near (p : 0 < B) (h : {V : ↑components | score c V ≤ B}.Infinite)
    (v : 0 < ε) : ∃ V : ↑components, score c V ≤ B ∧ dist (central V).val c < ε := by
  have f := measure_ne_top_of_subset all_subset Interior.finite_M
  have u : Summable (fun V : ↑components ↦ volume.real V.val) :=
    ENNReal.summable_toReal (component_sum.symm ▸ f : ∑' V : ↑components, volume V.val ≠ ⊤)
  obtain ⟨V,b,t⟩ := (h.frequently_cofinite.and_eventually
    (u.tendsto_cofinite_zero.eventually
      (gt_mem_nhds (by positivity : (0:ℝ) < ε^2*π/B)))).exists
  refine ⟨V,b,?_⟩
  rw [dist_comm]
  change score c V ≤ B at b
  have a : dist c (central V).val ^ 2 * π ≤ B * volume.real V.val := by
    refine (mul_le_mul_of_nonneg_left (center_estimate V).2 (sq_nonneg _)).trans ?_
    rw [← mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_right b measureReal_nonneg
  rw [lt_div_iff₀ p,mul_comm] at t
  exact lt_of_pow_lt_pow_left₀ 2 v.le (lt_of_mul_lt_mul_right (a.trans_lt t) Real.pi_pos.le)
end Copies
end
end MandelbrotArea.Periods.Surgery
