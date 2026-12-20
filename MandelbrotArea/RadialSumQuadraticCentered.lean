module

public import MandelbrotArea.RadialSumQuadraticCap
public import MandelbrotArea.RadialSumQuadraticAcceleration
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
# A central Schwarz estimate in the right half-plane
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

/-- Closed half-plane version of Schwarz at the central point. -/
public lemma centered_half_plane (p : 0 < r)
    (h : AnalyticOnNhd ℂ f (ball 0 r)) (u : f 0 = 1)
    (v : ∀ z ∈ ball (0:ℂ) r, 0 ≤ (f z).re) :
    r * ‖deriv f 0‖ ≤ 2 := by
  let G := fun z ↦ (f z - 1)/(f z + 1)
  have ne (z) (a : z ∈ ball (0:ℂ) r) : f z + 1 ≠ 0 := by
    apply ne_of_apply_ne Complex.re
    rw [Complex.add_re,Complex.one_re,Complex.zero_re]
    linarith only [v z a]
  have d (z) (a : z ∈ ball (0:ℂ) r) :=
    let k := (h z a).differentiableAt.hasDerivAt
    (k.sub_const (1:ℂ)).div (k.add_const (1:ℂ)) (ne z a)
  have m : MapsTo G (ball 0 r) (closedBall (G 0) 1) := by
    intro z a
    rw [show G 0 = 0 by simp [G,u],mem_closedBall_zero_iff]
    unfold G
    rw [norm_div,div_le_one (norm_pos_iff.mpr (ne z a))]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,
      Complex.normSq_sub,Complex.normSq_add,map_one (conj : ℂ →+* ℂ),mul_one]
    linarith only [v z a]
  have y := Complex.norm_deriv_le_div_of_mapsTo_ball (f:=G)
    (fun z a ↦ (d z a).differentiableAt.differentiableWithinAt) m p
  have e : deriv G 0 = deriv f 0 / 2 := by
    refine (d 0 (mem_ball_self p)).deriv.trans ?_
    simp only [u]
    ring
  rw [e,norm_div,Complex.norm_ofNat,div_le_div_iff₀ (by norm_num) p] at y
  linarith only [y]

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
