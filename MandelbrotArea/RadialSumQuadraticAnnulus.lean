module

public import MandelbrotArea.RadialSumQuadraticStrip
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
# A bound on the central logarithmic derivative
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

/-- The central logarithmic derivative from two-sided control of the modulus. -/
public theorem annulus (p : 0 < r) (d : 1 < B) (a : 0 < x)
    (h : AnalyticOnNhd ℂ f (ball 0 r)) (u : ‖f 0‖ = x)
    (v : ∀ z ∈ ball (0:ℂ) r, x/B ≤ ‖f z‖ ∧ ‖f z‖ ≤ B*x) :
    π * r * ‖deriv f 0‖ ≤ 4*Real.log B*x := by
  have b := one_pos.trans d
  have t (z) (e : z ∈ ball (0:ℂ) r) := (div_pos a b).trans_le (v z e).1
  obtain ⟨g,j,_,q⟩ := h.exists_log (fun z e ↦ norm_pos_iff.mp (t z e))
  have m := mem_ball_self (x:=(0:ℂ)) p
  have l (z) (e : z ∈ ball (0:ℂ) r) : (g z).re = Real.log ‖f z‖ := by
    rw [q _ e,Complex.norm_exp,Real.log_exp]
  have v₀ (z) (e : z ∈ ball (0:ℂ) r) : |(g z-g 0).re| ≤ Real.log B := by
    have lo := Real.log_le_log (div_pos a b) (v z e).1
    have hi := Real.log_le_log (t z e) (v z e).2
    rw [Real.log_div a.ne' b.ne'] at lo
    rw [Real.log_mul b.ne' a.ne'] at hi
    rw [Complex.sub_re,l z e,l 0 m,u,abs_le]
    constructor <;> linarith only [lo,hi]
  have y := centered_strip (f:=fun z ↦ g z-g 0) p (Real.log_pos d)
    (fun z e ↦ (j z e).sub analyticAt_const) (sub_self _) v₀
  have gd := (j 0 m).differentiableAt.hasDerivAt
  rw [(gd.sub_const (g 0)).deriv] at y
  have eq : f =ᶠ[𝓝 0] fun z ↦ Complex.exp (g z) :=
    Filter.eventually_of_mem (ball_mem_nhds _ p) (fun _ e ↦ q _ e)
  rw [eq.deriv_eq,gd.cexp.deriv,← q _ m,norm_mul,u]
  linarith only [mul_le_mul_of_nonneg_right y a.le]

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
