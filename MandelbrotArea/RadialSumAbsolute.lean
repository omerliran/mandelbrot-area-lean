module

public import MandelbrotArea.RadialSumPlane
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
# Absolute values of incoming and local terms at a prescribed pair of orders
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

@[expose] public def cost (t : Mode) (U : ↑components) :=
  if U = first then 0 else π * (‖modes U t.1‖ * ‖modes U t.2‖)

public lemma cost_nonneg (t : Mode) (U : ↑components) : 0 ≤ cost t U := by
  rw [cost]
  split <;> positivity

public theorem costs (t : Mode) : Summable (cost t) := by
  refine (component_total.summable.mul_left (size t)).of_nonneg_of_le
    (cost_nonneg t) fun U ↦ ?_
  rw [cost]
  split
  · exact (show 0 ≤ π * (‖modes U t.1‖ * ‖modes U t.2‖) by positivity).trans
      (product_bound U t.1 t.2)
  exact product_bound U t.1 t.2

public lemma entry_le (t : Mode) (U : ↑components) :
    ‖entry t U‖ ≤ cost t U := by
  rw [entry,cost]
  split
  · simp
  rw [product,norm_mul,Real.norm_of_nonneg Real.pi_pos.le,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    (by rw [norm_mul,Complex.norm_conj])) Real.pi_pos.le

public lemma diag_range (t : Mode) : 0 ≤ diag t ∧ diag t ≤ 1 := by
  rw [diag]
  split
  · exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by
      linarith [Nat.cast_nonneg (α:=ℝ) t.1])⟩
  · norm_num

public lemma diag_drop (t : Mode) (h : t ≠ (0,0)) : diag t ≤ 1/2 := by
  rw [diag]
  split
  next e =>
    have b : 0 < t.1 := Nat.pos_of_ne_zero fun a ↦ h (Prod.ext a (e.symm.trans a))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [show 1 ≤ (t.1:ℝ) by exact_mod_cast b]
  norm_num

public lemma defect_abs (U : ↑components) (t : Mode) (h : ‖z‖ = 1) :
    ‖defect U z t‖ ≤ π * (‖modes U t.1‖ * ‖modes U t.2‖) := by
  have b : ‖boundary U z t‖ ≤ π * (‖modes U t.1‖ * ‖modes U t.2‖) := by
    rw [boundary,norm_mul,Real.norm_of_nonneg Real.pi_pos.le,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
      (by simp [norm_pow,h])) Real.pi_pos.le
  by_cases d : t.1 = t.2
  · have e : boundary U z t = product U t.1 t.2 := by
      rw [boundary,product,d,Complex.mul_conj,Complex.mul_conj,
        Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,norm_mul,norm_pow,h,one_pow,mul_one]
    rw [defect,diagonal,← e,← sub_one_mul,norm_mul]
    apply le_trans _ b
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [diag_range t]
  rw [defect,diagonal,diag,ite_eq_right d,zero_mul,zero_sub,norm_neg]
  exact b

public lemma outgoing_abs (t : Mode) (e : Edge) :
    ‖outgoing t e‖ ≤ cost t e.1 * weight e.2 := by
  rw [outgoing,cost]
  split
  · simp
  rw [norm_mul,Real.norm_of_nonneg (weight_nonnegative _),mul_comm _ (weight _)]
  exact mul_le_mul_of_nonneg_left (defect_abs _ _ (unit_norm _)) (weight_nonnegative _)

public theorem incoming_abs (t : Mode) :
    (∑' U, ‖incomingPart t U‖) ≤ (∑' U, cost t U)*factor := by
  have b : HasSum (fun U ↦ ‖incomingPart t U‖) (∑' e, ‖outgoing t e‖) := by
    refine (distinct.hasSum_iff (f:=fun U ↦ ‖incomingPart t U‖) ?_).mp
      ((outgoing_summable t).norm.hasSum.congr_fun ?_)
    · exact fun U h ↦ by rw [incomingPart,Function.extend_apply' _ _ _ h,norm_zero]
    · exact fun e ↦ by rw [comp_apply,incomingPart,distinct.extend_apply]
  rw [b.tsum_eq]
  exact hasSum_le (outgoing_abs t) (outgoing_summable t).norm.hasSum
    ((costs t).hasSum.mul weights
      (summable_mul_of_summable_norm (costs t).norm weights.summable.norm))

end Affine

end
end MandelbrotArea.Periods.RadialSum
