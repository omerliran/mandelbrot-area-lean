module

public import MandelbrotArea.RadialSumModes
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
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
/-!
# Summing a fixed pair of orders over the entire satellite tree
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

open scoped Classical

@[expose] public def size (t : Mode) := ((t.1:ℝ)+(t.2:ℝ)+2)/2

public lemma boundary_bound (U : ↑components) (t : Mode) (h : ‖z‖ = 1) :
    ‖boundary U z t‖ ≤ size t * volume.real U.val := by
  rw [boundary,norm_mul,Real.norm_of_nonneg Real.pi_pos.le,Real.norm_eq_abs]
  refine le_trans (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) Real.pi_pos.le) ?_
  simpa [norm_pow,h,size] using product_bound U t.1 t.2

public lemma defect_bound (U : ↑components) (t : Mode) (h : ‖z‖ = 1) :
    ‖defect U z t‖ ≤ (‖diag t‖+1) * size t * volume.real U.val := by
  rw [defect,add_mul,one_mul,add_mul,mul_assoc]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (boundary_bound U t h))
  rw [diagonal,norm_mul]
  exact mul_le_mul_of_nonneg_left (product_small U t.1 t.2) (norm_nonneg _)

@[expose] public def entry (t : Mode) (U : ↑components) :=
  if U = first then 0 else product U t.1 t.2

@[expose] public def covariance (t : Mode) := ∑' U, entry t U

public lemma entries (t : Mode) : HasSum (entry t) (covariance t) := by
  suffices b : Summable (entry t) from b.hasSum
  refine Summable.of_norm_bounded (products t.1 t.2).norm fun U ↦ ?_
  rw [entry]
  split <;> simp

@[expose] public def outgoing (t : Mode) (e : Edge) :=
  if e.1 = first then 0 else weight e.2 * defect e.1 e.2.val t

public theorem outgoing_summable (t : Mode) : Summable (outgoing t) := by
  have b := component_total.summable.mul_left ((‖diag t‖+1)*size t)
  apply Summable.of_norm_bounded (summable_mul_of_summable_norm b.norm weights.summable.norm)
  rintro ⟨U,w⟩
  have e := mul_le_mul_of_nonneg_left (defect_bound U t (unit_norm w)) (weight_nonnegative w)
  change ‖outgoing t (U,w)‖ ≤ (‖diag t‖+1)*size t * volume.real U.val * weight w
  rw [mul_comm _ (weight w),outgoing]
  split
  · rw [norm_zero]
    exact (mul_nonneg (weight_nonnegative w) (norm_nonneg _)).trans e
  rw [norm_mul,Real.norm_of_nonneg (weight_nonnegative w)]
  exact e

public theorem outgoing_total (t : Mode) :
    HasSum (outgoing t) ((factor*diag t - gram t.1 t.2) * covariance t) := by
  have r (U : ↑components) : HasSum (fun w ↦ outgoing t (U,w))
      ((factor*diag t - gram t.1 t.2)*entry t U) := by
    by_cases e : U = first
    · simp [outgoing,entry,e]
    · simpa [outgoing,entry,e] using transmitted U t
  have a := outgoing_summable t
  exact a.hasSum_iff.mpr ((a.hasSum.prod_fiberwise
    (g:=fun U ↦ (factor*diag t - gram t.1 t.2)*entry t U) r).unique
    ((entries t).mul_left _))

@[expose] public def incomingPart (t : Mode) :=
  Function.extend target (outgoing t) (fun _ ↦ 0)

public theorem incoming_total (t : Mode) :
    HasSum (incomingPart t) ((factor*diag t - gram t.1 t.2) * covariance t) :=
  (distinct.hasSum_iff (f:=incomingPart t)
    (fun _ h ↦ Function.extend_apply' _ _ _ h)).mp
    ((outgoing_total t).congr_fun fun e ↦ distinct.extend_apply (outgoing t) (fun _ ↦ 0) e)

end Affine

end
end MandelbrotArea.Periods.RadialSum
