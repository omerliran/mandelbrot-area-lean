module

public import MandelbrotArea.RadialSumWeightedZeroSimple
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The real signed correction at positive and negative weights
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Weighted
open MandelbrotArea.Periods.RadialSum.Affine
open scoped Classical

variable {χ : ℕ → ℝ} {t v u α β : ℝ} {f₀ : ↑components → ℝ}
namespace Zeros

@[expose] public def value (f : ℕ → ℝ) (t : ℝ) := ∑' k, f k*t^k

public theorem bound_term (f : ℕ → ℝ) (k : ℕ) (a : t ∈ Icc (-1 : ℝ) 1) :
    ‖f k*t^k‖ ≤ |f k| := by
  rw [norm_mul,norm_pow,Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_le.mpr a))

public theorem expansion (h : Summable χ) (b : t ∈ Icc (-1 : ℝ) 1) :
    HasSum (fun k ↦ χ k*t^k) (value χ t) :=
  (h.abs.of_norm_bounded fun k ↦ bound_term _ k b).hasSum

public theorem continuous (h : Summable χ) : ContinuousOn (value χ) (Icc (-1 : ℝ) 1) :=
  continuousOn_tsum (f:=fun k t ↦ χ k*t^k)
    (fun _ ↦ (continuous_const.mul (continuous_id.pow _)).continuousOn)
    h.abs (fun k _ ↦ bound_term _ k)

public theorem evaluate {ι : Type*} {f : ι → ℝ} (g : Summable f) (N : ι → ℕ)
    (b : t ∈ Icc (-1 : ℝ) 1) : value (fun k ↦ tail N f k 0) t = tail N f 0 t := by
  have p : HasSum (fun i ↦ factor 0 (N i) t*f i) (tail N f 0 t) := by
    apply Summable.hasSum
    refine Summable.of_norm_bounded g.abs fun i ↦ ?_
    simpa only [factor,Nat.zero_le,ite_true,Nat.sub_zero,mul_comm] using
      bound_term (fun _ ↦ f i) (N i) b
  unfold value
  refine HasSum.tsum_eq ((p.tsum_fiberwise N).congr_fun fun k ↦ ?_)
  dsimp only [tail]
  rw [← tsum_mul_right,tsum_subtype _ (fun i ↦ factor 0 (N i) t*f i)]
  refine tsum_congr fun i ↦ ?_
  simp only [Set.indicator,mem_preimage,mem_singleton_iff,factor_zero]
  by_cases a : N i = k
  · simp [factor,a,mul_comm]
  simp [a]

public theorem real_eq (t : ℝ) : F t = value C t := by
  simp [F,value,Complex.ofReal_tsum]

public theorem agrees (a : 0 ≤ t) (b : t ≤ 1) : value C t = change t :=
  (evaluate balance_total.summable (padicValNat 2) ⟨by linarith,b⟩).trans (pieces_zero a b)

public theorem center : 0 < value C 0 := by
  rw [value,tsum_eq_single 0 (fun i u ↦ by rw [zero_pow u,mul_zero]),pow_zero,mul_one]
  exact first_pos

public theorem ends (v : volume.real attracting ≤ 1.50714139)
    (b : t ∈ Icc (-1 : ℝ) 1) (a : t^2 = 1) : value C t < 0 := by
  have s : HasSum (fun k ↦ away k*t^k) (value C t-C 2) := by
    refine ((expansion corrections.summable b).sub (hasSum_ite_eq 2 (C 2))).congr_fun fun k ↦ ?_
    by_cases d : k = 2
    · subst k; simp [away,a]
    simp [away,d]
  have h := s.norm_le_of_bounded remainder.abs.hasSum (fun k ↦ bound_term _ k b)
  rw [Real.norm_eq_abs] at h
  linarith only [(abs_le.mp h).2,dominant v]

end Zeros

end Weighted

end
end MandelbrotArea.Periods.RadialSum
