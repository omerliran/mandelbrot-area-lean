module

public import MandelbrotArea.RadialSumQuadraticMajorant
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
# Positive frequencies from the real part alone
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

open Real (circleAverage)

/-- A positive frequency can be computed from twice the real part. -/
public theorem inner_real_fourier (h : AnalyticOnNhd ℂ f (ball 0 1))
    (a : 0 ≤ r) (p : r < 1) (l : 0 < j) :
    coeff f j * (r:ℂ)^j =
      circleAverage (fun z ↦ (f (r*z) + conj (f (r*z))) * conj (z^j)) 0 1 := by
  let G := fun z : ℂ ↦ f (r*z)*z^j
  have s := scaled_analytic h a p
  have g : AnalyticOnNhd ℂ G (closedBall 0 1) :=
    fun z e ↦ (s z e).mul (analyticAt_id.pow j)
  have c := s.continuousOn.mono sphere_subset_closedBall
  have d := (g.continuousOn.mono sphere_subset_closedBall).circleIntegrable zero_le_one
  have b : circleAverage (fun z ↦ conj (G z)) 0 1 = 0 := by
    change circleAverage (Complex.conjCLE.toContinuousLinearMap ∘ G) 0 1 = 0
    rw [Complex.conjCLE.toContinuousLinearMap.circleAverage_comp_comm d,unit_average g]
    simp [G,zero_pow l.ne']
  have v : CircleIntegrable (fun z ↦ f (r*z)*conj (z^j)) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one (c.mul (by fun_prop))
  have w : CircleIntegrable (fun z ↦ conj (G z)) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one
      (Complex.continuous_conj.comp_continuousOn
        (g.continuousOn.mono sphere_subset_closedBall))
  simp only [add_mul,← map_mul]
  rw [Real.circleAverage_fun_add v w,b,add_zero,inner_fourier h a p]

public theorem inner_caratheodory (h : AnalyticOnNhd ℂ f (ball 0 1))
    (u : ∀ z ∈ ball (0:ℂ) 1, 0 ≤ (f z).re) (a : 0 ≤ r) (p : r < 1) (l : 0 < j) :
    ‖coeff f j‖ * r^j ≤ 2*(f 0).re := by
  have s := scaled_analytic h a p
  have c := s.continuousOn.mono sphere_subset_closedBall
  rw [← Real.norm_of_nonneg a,← Complex.norm_real,← norm_pow,← norm_mul,
    inner_real_fourier h a p l]
  have d : (fun z : ℂ ↦ f (r*z)) 0 = f 0 := by simp
  rw [← d]
  refine average_majorant ?_ s ?_
  · exact (c.add (Complex.continuous_conj.comp_continuousOn c)).mul
      (show ContinuousOn (fun z : ℂ ↦ conj (z^j)) _ by fun_prop)
  intro z e
  have n := u ((r:ℂ)*z) (by
    rw [mem_ball_zero_iff,norm_mul,e,mul_one,Complex.norm_real,Real.norm_of_nonneg a]
    exact p)
  rw [norm_mul,Complex.add_conj,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    Complex.norm_conj,norm_pow,e,one_pow,mul_one]

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
