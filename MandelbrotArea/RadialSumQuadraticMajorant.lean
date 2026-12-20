module

public import MandelbrotArea.RadialSumQuadraticInnerFourier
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
# Real-part majorants for all Taylor coefficients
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

public lemma unit_average (h : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    circleAverage f 0 1 = f 0 :=
  DiffContOnCl.circleAverage
    (h.differentiableOn.diffContOnCl_ball (by rw [abs_one]))

public lemma average_majorant (c : ContinuousOn f (Metric.sphere 0 1))
    (h : AnalyticOnNhd ℂ g (closedBall 0 1))
    (e : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ B*(g z).re) :
    ‖circleAverage f 0 1‖ ≤ B*(g 0).re := by
  have a := h.continuousOn.mono sphere_subset_closedBall
  have m : circleAverage (fun z ↦ B*(g z).re) 0 1 = B*(g 0).re := by
    have t : circleAverage (fun z ↦ (g z).re) 0 1 = (g 0).re := by
      change circleAverage (Complex.reCLM ∘ g) 0 1 = _
      rw [Complex.reCLM.circleAverage_comp_comm (a.circleIntegrable zero_le_one),
        unit_average h]
      rfl
    exact (Real.circleAverage_fun_smul (a:=B) (f:=fun z ↦ (g z).re)).trans
      (congrArg (B * ·) t)
  refine Real.norm_circleAverage_le_circleAverage_norm.trans
    ((Real.circleAverage_mono (c.norm.circleIntegrable zero_le_one) ?_ ?_).trans_eq m)
  · exact (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn a)).circleIntegrable
      zero_le_one
  intro z u
  exact e z (by simpa using u)

public theorem coeff_majorant (u : AnalyticOnNhd ℂ f (ball 0 1))
    (h : AnalyticOnNhd ℂ g (ball 0 1)) (a : 0 ≤ r) (p : r < 1)
    (e : ∀ z : ℂ, ‖z‖ = r → ‖f z‖ ≤ B*(g z).re) (j : ℕ) :
    ‖coeff f j‖ * r^j ≤ B*(g 0).re := by
  have c := (scaled_analytic u a p).continuousOn.mono sphere_subset_closedBall
  rw [← Real.norm_of_nonneg a,← Complex.norm_real,← norm_pow,← norm_mul,
    inner_fourier u a p]
  have G := scaled_analytic h a p
  have l : (fun z : ℂ ↦ g (r*z)) 0 = g 0 := by simp
  rw [← l]
  refine average_majorant (c.mul (show ContinuousOn (fun z : ℂ ↦ conj (z^j)) _ by fun_prop)) G ?_
  intro z y
  change ‖f ((r:ℂ)*z)*conj (z^j)‖ ≤ B*(g ((r:ℂ)*z)).re
  simp only [norm_mul,Complex.norm_conj,norm_pow,y,one_pow,mul_one]
  exact e _ (by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg a,y,mul_one])

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
