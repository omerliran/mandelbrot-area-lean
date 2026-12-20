module

public import MandelbrotArea.RadialSumQuadraticEnvelope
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

/-!
# The absolute product of velocity and acceleration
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

variable {v : Turn} {M : ℝ}

@[expose] public def bend (U : ↑components) (v : Turn) :=
  ‖velocity (target (U,v)) 1‖ * ‖acceleration (target (U,v)) 1‖

public theorem child_bend (h : Envelope U M) (v : Turn) :
    bend U v ≤ M^2*(‖invariant U v‖*discount 4 v + discount 6 v) := by
  obtain ⟨R,t⟩ := contact U v
  have a := ratio_positive v
  have d := (h.2 v).1
  have b := (h.2 v).2
  have x : ‖acceleration (target (U,v)) 1‖ ≤
      ratio v^2*M + ‖invariant U v‖*(ratio v*M) := by
    rw [acceleration_contact t,← invariant_eq t]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg a.le,norm_mul,child_speed]
    gcongr
  rw [bend,child_speed]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left d a.le) x (norm_nonneg _)
    (mul_nonneg a.le h.1.le)).trans_eq ?_
  rw [← ratio_power v 2,← ratio_power v 3]
  ring

public theorem bend_linear (h : Envelope U M) (b : Linear U B) (v : Turn) :
    bend U v ≤ M^2*(B*discount 3 v+discount 6 v) := by
  refine (child_bend h v).trans (mul_le_mul_of_nonneg_left
    (add_le_add_left ?_ _) (sq_nonneg _))
  have p := turn_order_pos v
  unfold discount
  exact (mul_le_mul_of_nonneg_right (b v) (by positivity)).trans_eq (by field_simp)

public theorem pairing_bend (U : ↑components) (v : Turn) :
    |pairing (target (U,v)) 1| ≤ bend U v := by
  unfold pairing bend
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul,Complex.norm_conj,mul_comm])

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
