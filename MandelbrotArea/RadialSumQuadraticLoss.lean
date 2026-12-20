module

public import MandelbrotArea.RadialSumQuadraticSlopeTail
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
# Unconditional control of negative child curvature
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

variable {M : ℝ}

@[expose] public def loss (U : ↑components) (v : Turn) :=
  max 0 (-pairing (target (U,v)) 1)

@[expose] public def inheritedBend (U : ↑components) (v : Turn) :=
  discount 6 v * pairing U v.val

@[expose] public def totalBend (U : ↑components) (v : Turn) :=
  pairing (target (U,v)) 1 + inheritedBend U v

public theorem total_nonneg (U : ↑components) (v : Turn) :
    0 ≤ totalBend U v := by
  rw [totalBend,child_pairing,inheritedBend,sub_add_cancel]
  have k := invariant_nonnegative U v
  unfold discount
  positivity

public theorem loss_upper (U : ↑components) (v : Turn) :
    loss U v ≤ |inheritedBend U v| := by
  refine max_le (abs_nonneg _) (le_trans ?_ (le_abs_self _))
  exact neg_le_iff_add_nonneg.mpr (by
    rw [add_comm]
    exact total_nonneg U v)

public theorem inherited_bounded (h : Envelope U M) (v : Turn) :
    |inheritedBend U v| ≤ M^2*discount 6 v := by
  rw [inheritedBend,abs_mul,abs_of_nonneg (by unfold discount; positivity :
    0 ≤ discount 6 v),mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by unfold discount; positivity)
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,Complex.norm_conj,sq]
  exact mul_le_mul (h.2 v).2 (h.2 v).1 (norm_nonneg _) h.1.le

public theorem inherited_summable (U : ↑components) : Summable (inheritedBend U) := by
  obtain ⟨M,h⟩ := envelope_exists U
  exact Summable.of_norm_bounded ((discount_sum (show 3 ≤ 6 by decide)).summable.mul_left (M^2))
    (inherited_bounded h)

/-- Negative curvature at the roots is summable without any extension input. -/
public theorem loss_summable (U : ↑components) : Summable (loss U) :=
  Summable.of_nonneg_of_le (fun _ ↦ le_max_left _ _) (loss_upper U) (inherited_summable U).abs

public theorem finite_loss (h : Envelope U M) (t : 0 < q)
    (S : Finset Turn) (a : ∀ v ∈ S, q < orderOf v.val) :
    (∑ v ∈ S, loss U v) ≤ M^2/(4*(q:ℝ)^4) := by
  refine (Finset.sum_le_sum fun v _ ↦
    (loss_upper U v).trans (inherited_bounded h v)).trans ?_
  rw [← Finset.mul_sum]
  simpa only [Nat.cast_ofNat,mul_one_div] using mul_le_mul_of_nonneg_left (denominator_tail (by decide : 0 < 4) t S a)
    (sq_nonneg M)

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
