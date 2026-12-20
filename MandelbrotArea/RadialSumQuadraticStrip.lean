module

public import MandelbrotArea.RadialSumQuadraticCentered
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

/-!
# A sharp derivative inequality in a strip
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

/-- Transfer the strip to the right half-plane before applying Schwarz. -/
public theorem centered_strip (p : 0 < r) (d : 0 < B)
    (h : AnalyticOnNhd ℂ f (ball 0 r)) (u : f 0 = 0)
    (v : ∀ z ∈ ball (0:ℂ) r, |(f z).re| ≤ B) :
    π * r * ‖deriv f 0‖ ≤ 4*B := by
  let a : ℝ := π/(2*B)
  have ap : 0 < a := by unfold a; positivity
  have e : a*B = π/2 := by unfold a; field_simp
  let G := fun z ↦ Complex.exp ((a:ℂ)*f z*Complex.I)
  have ha (z) (b : z ∈ ball (0:ℂ) r) : AnalyticAt ℂ G z :=
    ((analyticAt_const.mul (h z b)).mul analyticAt_const).cexp
  have v₀ (z) (b : z ∈ ball (0:ℂ) r) : 0 ≤ (G z).re := by
    unfold G
    rw [Complex.exp_re]
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ?_)
    rw [Complex.mul_I_im,Complex.re_ofReal_mul,← e,mem_Icc,← mul_neg]
    exact ⟨mul_le_mul_of_nonneg_left (abs_le.mp (v z b)).1 ap.le,
      mul_le_mul_of_nonneg_left (abs_le.mp (v z b)).2 ap.le⟩
  have y := centered_half_plane p ha (by simp [G,u]) v₀
  have k := (h 0 (mem_ball_self p)).differentiableAt.hasDerivAt
  have j : deriv G 0 = (a:ℂ)*deriv f 0*Complex.I := by
    refine (((k.const_mul (a:ℂ)).mul_const Complex.I).cexp).deriv.trans ?_
    simp [u]
  rw [j,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_of_nonneg ap.le] at y
  unfold a at y
  field_simp at y
  linarith only [y]

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
