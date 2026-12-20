module

public import MandelbrotArea.RadialSumQuadraticPooled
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
# Two exact angular means for all children and a uniform tail on compact disks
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

public theorem pooled_mean (U : ↑components) (l : |r| < 1) :
    Real.circleAverage (pooled U) 0 r = ((∑' v, rootWeight U v : ℝ):ℂ) := by
  have H : Real.circleAverage (pooled U) 0 r = pooled U 0 :=
    DiffContOnCl.circleAverage ((pooled_regular U).differentiableOn.diffContOnCl_ball
      (closedBall_subset_ball l))
  rw [H,pooled,Complex.ofReal_tsum]
  exact tsum_congr (fun v ↦ response_zero U v)

public theorem main_pooled (l : |r| < 1) :
    Real.circleAverage (pooled first) 0 r = ((zeta 3-1)/(2*zeta 4):ℝ) := by
  rw [pooled_mean first l,show (∑' v, rootWeight first v) = _ from
    (main_energy_sum.congr_fun (fun v ↦ root_weight first v)).tsum_eq]

public theorem disk_pooled (l : |r| < 1) :
    Real.circleAverage (pooled disk) 0 r = (mass 4/16:ℝ) := by
  rw [pooled_mean disk l,show (∑' v, rootWeight disk v) = _ from
    (disk_energy_sum.congr_fun (fun v ↦ root_weight disk v)).tsum_eq]

public theorem pooled_lower (U : ↑components) (e : z ∈ ball (0:ℂ) 1) (S : Finset Turn) :
    (∑ v ∈ S, (response U v z).re) ≤ (pooled U z).re := by
  have h := Complex.hasSum_re (response_summable U e).hasSum
  exact h.tsum_eq ▸ h.summable.sum_le_tsum S fun v _ ↦ response_nonneg U v e

public theorem pooled_tail (h : Envelope U M) (t : 0 < q) (e : z ∈ ball (0:ℂ) 1)
    (S : Finset Turn) (l : ∀ v ∈ S, q < orderOf v.val) :
    (∑ v ∈ S, ‖response U v z‖) ≤ (1+‖z‖)/(1-‖z‖)*(M^2/(2*(q:ℝ)^2)) := by
  have p := mem_ball_zero_iff.mp e
  have a : 0 ≤ (1+‖z‖)/(1-‖z‖) := div_nonneg (by positivity) (sub_nonneg.mpr p.le)
  refine (Finset.sum_le_sum (fun v _ ↦ response_bound U v le_rfl p)).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ a
  refine (Finset.sum_le_sum (fun v _ ↦ weight_bound h v)).trans ?_
  rw [← Finset.sum_mul]
  have y := mul_le_mul_of_nonneg_right (denominator_tail (by decide : 0 < 2) t S l)
    (sq_nonneg M)
  norm_num at y
  exact y.trans_eq (by ring)

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
