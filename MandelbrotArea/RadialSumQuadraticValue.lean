module

public import MandelbrotArea.RadialSumQuadraticRows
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

/-!
# An exact transfer identity in six zeta values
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

/-- Coefficients of the real quadratic form that includes the
current chart together with all its propagated descendants. -/
@[expose] public def alpha : ℝ := 1/(1-mass 4)
@[expose] public def beta : ℝ := alpha*(cosine 4+cosine 6)/(1+cosine 6)
@[expose] public def gamma : ℝ :=
  (1/2+alpha*(mass 4+2*mass 6+mass 8)-2*beta*(mass 6+mass 8))/(1-mass 8)

@[expose] public def value (u : Pair) : ℝ :=
  alpha*‖u.1‖^2+2*beta*mixed u+gamma*‖u.2‖^2

public lemma angle_pos (h : 3 ≤ p) : 0 < 1+cosine p := by
  have t := zeta_pos (show 1 < p by omega)
  rw [cosine,add_sub_cancel]
  positivity

public lemma alpha_eq : alpha*(1-mass 4) = 1 :=
  div_mul_cancel₀ _ (sub_pos.mpr (mass_lt (by decide : 3 ≤ 4))).ne'

public lemma beta_eq : beta*(1+cosine 6) = alpha*(cosine 4+cosine 6) :=
  div_mul_cancel₀ _ (angle_pos (by decide : 3 ≤ 6)).ne'

public lemma gamma_eq :
    gamma*(1-mass 8) = 1/2+alpha*(mass 4+2*mass 6+mass 8)-2*beta*(mass 6+mass 8) :=
  div_mul_cancel₀ _ (sub_pos.mpr (mass_lt (by decide : 3 ≤ 8))).ne'

public theorem row_identity (u : Pair) :
    alpha*firstRow u + 2*beta*crossRow u + gamma*(mass 8*‖u.2‖^2) =
      value u - energy u := by
  unfold firstRow crossRow value energy
  linear_combination -‖u.1‖^2 * alpha_eq - 2*mixed u * beta_eq - ‖u.2‖^2 * gamma_eq

public theorem value_sum (u : Pair) :
    HasSum (fun w ↦ value (shift w u)) (value u - energy u) := by
  rw [← row_identity]
  exact (((first_row u).mul_left alpha).add ((cross_row u).mul_left (2*beta))).add
    ((last_row u).mul_left gamma)

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
