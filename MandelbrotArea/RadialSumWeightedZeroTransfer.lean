module

public import MandelbrotArea.RadialSumWeightedZeroAnalytic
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
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Exact transfer from layer areas for both signs of the weight
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Weighted
open MandelbrotArea.Periods.RadialSum.Affine
open scoped Classical

variable {χ : ℕ → ℝ} {t v u α β : ℝ} {f₀ : ↑components → ℝ}
namespace Zeros
open Candidate.Parity

@[expose] public def flux (k : ℕ) := N (k+1) - if k = 0 then π/(30*fourth) else 0

public theorem unit (k : ℕ) : flux k = (1+oddWeight)/16*(X k+input k) := by
  rw [flux,next,add_sub_cancel_right]

public theorem transfer (k : ℕ) :
    flux (k+1) = (1+oddWeight)/16*X (k+1) + flux k/8 := by
  rw [unit,unit,input]
  unfold X
  ring

public theorem summable_flux : Summable flux :=
  ((summable_nat_add_iff 1).mpr negative_sum.summable).sub (hasSum_ite_eq 0 _).summable

public theorem iterate (p : Summable χ) (b : t ∈ Icc (-1 : ℝ) 1) :
    value χ t = χ 0+t*value (fun k ↦ χ (k+1)) t := by
  rw [value,value,(expansion p b).summable.tsum_eq_zero_add,← tsum_mul_left,pow_zero,mul_one]
  congr 1
  exact tsum_congr fun k ↦ by rw [pow_succ]; ring

public theorem propagate (b : t ∈ Icc (-1 : ℝ) 1) :
    value flux t = rate t * (value X t + π/2) := by
  have f := expansion ((summable_nat_add_iff 1).mpr summable_flux) b
  have x := expansion ((summable_nat_add_iff 1).mpr areas.summable) b
  have g := expansion summable_flux b
  have l : value (fun k ↦ flux (k+1)) t =
      (1+oddWeight)/16 * value (fun k ↦ X (k+1)) t + (1/8)*value flux t := by
    refine f.unique (((x.mul_left _).add (g.mul_left _)).congr_fun fun k ↦ ?_)
    rw [transfer]
    ring
  have p : 0 < 8-t := by linarith only [b.2]
  have h := iterate summable_flux b
  rw [l,unit,input] at h
  rw [iterate areas.summable b,rate]
  field_simp
  linear_combination 32*h

public theorem incoming (b : t ∈ Icc (-1 : ℝ) 1) :
    value N t = π*oddBase+t*(rate t*(value X t + π/2)+π/(30*fourth)) := by
  rw [iterate negative_sum.summable b,first,← propagate b]
  have a := expansion ((summable_nat_add_iff 1).mpr negative_sum.summable) b
  have h := expansion summable_flux b
  congr 2
  refine a.unique ((h.add (hasSum_ite_eq 0 _)).congr_fun fun k ↦ ?_)
  by_cases u : k = 0
  · subst k; simp [flux]
  simp [flux,u]

public theorem formula (b : t ∈ Icc (-1 : ℝ) 1) :
    value C t = (1-oddWeight-t*rate t)*value X t - π*oddBase -
      t*(rate t*(π/2)+π/(30*fourth)) := by
  have h : value C t = (1-oddWeight)*value X t-value N t := by
    refine (expansion corrections.summable b).unique
      (((expansion areas.summable b).mul_left _).sub
        (expansion negative_sum.summable b) |>.congr_fun fun k ↦ ?_)
    rw [decompose,P]
    ring
  rw [h,incoming b]
  ring

end Zeros

end Weighted

end
end MandelbrotArea.Periods.RadialSum
