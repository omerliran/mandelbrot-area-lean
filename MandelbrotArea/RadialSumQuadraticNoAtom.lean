module

public import MandelbrotArea.RadialSumQuadraticPooledFatou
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
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

/-!
# No pole in the absolute response on approaching the attachment
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

namespace Quadratic
open scoped Classical
variable {s₁ s₂ : ℕ} {x₀ y₀ : ℂ}

variable {v : Turn} {Z L H : ℂ → ℂ} {t δ M : ℝ}

/-- Uniformly over all ways of approaching 1 in the disk, there is
no pole of order one even for the sum of absolute values. -/
public theorem no_contact_atom (U : ↑components) :
    Tendsto (fun z : ℂ ↦ (1-‖z‖)*∑' v, ‖response U v z‖)
      (𝓝[ball (0:ℂ) 1] 1) (𝓝 0) := by
  let W := fun (z : ℂ) (v : Turn) ↦ (1-‖z‖)*‖response U v z‖
  have h : Tendsto (fun z ↦ ∑' v, W z v)
      (𝓝[ball (0:ℂ) 1] 1) (𝓝 (∑' _v : Turn, (0:ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence ((weight_summable U).mul_left 2)
    · intro v
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have n : Tendsto (fun z : ℂ ↦ ‖z‖) (𝓝 1) (𝓝 ‖(1:ℂ)‖) := tendsto_id.norm
      have q := ((tendsto_const_nhds (x:=(1:ℝ))).sub n).mul (response_limit U v).norm
      simpa only [norm_one,sub_self,zero_mul] using q
    filter_upwards [self_mem_nhdsWithin] with z e v
    have l := mem_ball_zero_iff.mp e
    have p := sub_pos.mpr l
    have a := mul_le_mul_of_nonneg_left (response_bound U v le_rfl l) p.le
    rw [← mul_assoc,mul_div_cancel₀ _ p.ne'] at a
    unfold W
    rw [Real.norm_of_nonneg (mul_nonneg p.le (norm_nonneg _))]
    exact a.trans (mul_le_mul_of_nonneg_right (by linarith only [l]) (sq_nonneg _))
  simpa only [W,tsum_zero,tsum_mul_left] using h

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
