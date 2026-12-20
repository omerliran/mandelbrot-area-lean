module

public import MandelbrotArea.RadialSumQuadraticAdjustment
public import MandelbrotArea.RadialSumTipPowers
public import MandelbrotArea.RadialSumCandidateFourIncoming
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
# Incorporating the exact period-two disk and every one of its descendants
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

public lemma order_minus : orderOf (-1:ℂ) = 2 :=
  IsPrimitiveRoot.iff_orderOf.mp (IsPrimitiveRoot.neg_one 0 (by decide))

@[expose] public def halfTurn : Turn := ⟨-1,by change 1 < orderOf (-1:ℂ); rw [order_minus]; decide⟩
@[expose] public def disk := target (first,halfTurn)

public lemma disk_period : period disk = 2 := by
  obtain ⟨R,h⟩ := contact first halfTurn
  rw [disk,h.periods,first_period,one_mul]
  exact order_minus

public lemma disk_ne : disk ≠ first := by
  intro a
  exact (by decide : (2:ℕ) ≠ 1) (disk_period.symm.trans ((congrArg period a).trans first_period))

public lemma disk_chart : chart disk = (1/4,0) := by
  have e := Tip.two_at disk_period
  have d : deriv (fun z : ℂ ↦ -1+z/4) = fun _ ↦ 1/4 := by
    funext z
    exact (((hasDerivAt_id' z).div_const 4).const_add (-1)).deriv
  rw [chart_deriv,e.deriv_eq,e.deriv.deriv_eq,d,deriv_const]

public lemma disk_propagated : shift halfTurn (chart first) = (9/32,-1/32) := by
  rw [main_chart]
  norm_num [shift,halfTurn,ratio,discount,order_minus]

public lemma tail_disk : tail disk = 0 := by
  rw [tail,disk_chart,Candidate.Four.two_area disk_period]
  norm_num [energy,norm_div]
  ring

/-- Exact signed effect of propagating the period-two disk
instead of the quadratic part induced by the parent tangent. -/
public theorem disk_correction :
    correction disk = π*(-17*alpha+18*beta-gamma)/1024 := by
  rw [correction,tail_disk,zero_add,difference,ite_eq_right disk_ne,treeArea,
    disk_chart,disk,forecast_edge,childArea]
  change π*value (1/4,0) - π*value (shift halfTurn (chart first)) = _
  rw [disk_propagated]
  norm_num [value,mixed,norm_div,map_ofNat]
  ring

public theorem disk_negative : correction disk < 0 := by
  rw [disk_correction]
  have a : -17*alpha+18*beta-gamma < 0 := by
    linarith only [alpha_bounds.1,beta_bounds.2,gamma_floor]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg Real.pi_pos a) (by norm_num)

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
