module

public import MandelbrotArea.FaberMean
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
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# A compact potential and a boundary comparison
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w a b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ} {A : ℂ →L[ℝ] ℂ}

public lemma circle_finite (p : 0 ≤ R)
    (a : ∀ z ∈ closedBall 0 R, ContDiffAt ℝ 1 f z) :
    CircleIntegrable (fun z ↦ z*f z) 0 R :=
  (continuousOn_id.mul (fun z h ↦
    (a z (sphere_subset_closedBall h)).continuousAt.continuousWithinAt)).circleIntegrable p

public theorem compare (p : 0 ≤ R)
    (a : ∀ z ∈ closedBall 0 R, ContDiffAt ℝ 1 f z)
    (b : ∀ z ∈ closedBall 0 R, ContDiffAt ℝ 1 g z)
    (A : AnalyticOnNhd ℂ u (closedBall 0 R)) (B : AnalyticOnNhd ℂ v (closedBall 0 R))
    (E : ∀ z ∈ sphere 0 R, z*f z-z*g z = u z+conj (v z)+c) :
    (∫ z in ball (0:ℂ) R, bar f z) - (∫ z in ball (0:ℂ) R, bar g z) =
      (2*π) • (u 0+conj (v 0)+c) := by
  rw [circle p a,circle p b,← smul_sub,← Real.circleAverage_sub
    (circle_finite p a) (circle_finite p b),← mean_pair p A B c]
  congr 1
  exact Real.circleAverage_congr_sphere (by rw [abs_of_nonneg p];exact E)

public lemma zero (a : ∀ z, ContDiffAt ℝ 1 f z) (p : 0 < R)
    (b : ∀ z, R ≤ ‖z‖ → f z = 0) : (∫ z, bar f z) = 0 := by
  have S : ∀ z ∉ ball (0:ℂ) (R+1), bar f z = 0 := by
    intro z h
    rw [mem_ball_zero_iff,not_lt] at h
    have E : f =ᶠ[𝓝 z] fun _ ↦ (0:ℂ) :=
      (continuous_norm.continuousAt.eventually
        (lt_mem_nhds (show R < ‖z‖ by linarith only [h]))).mono fun w l ↦ b w l.le
    simp [bar,E.fderiv_eq]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero S,green
    (show 0 ≤ R+1 by positivity) (fun z _ ↦ a z)]
  have E (t : ℝ) : radial f (R+1,t) = 0 := by
    rw [radial,b,mul_zero]
    rw [point_norm,abs_of_pos (by dsimp;positivity)]
    exact le_add_of_nonneg_right zero_le_one
  simp only [E,intervalIntegral.integral_zero]
end
end MandelbrotArea.Faber
