module

public import MandelbrotArea.RadialSumQuadraticSmall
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
# The inherited contributions for the cardioid and the disk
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

public lemma real_difference (U : ↑components) (v : Turn) :
    (forcedTerm U v-endpointTerm U v).re =
      inheritedBend U v + discount 4 v * ‖velocity U v.val‖^2 := by
  rw [endpoint_identity,Complex.add_re,Complex.ofReal_re,Complex.re_ofReal_mul]
  rfl

public lemma main_energy (v : Turn) :
    ‖velocity first v.val‖^2 = (1-v.val.re)/2 := by
  rw [(cardioid_jets v).1,norm_div,norm_mul,unit_norm,one_mul,Complex.norm_two,div_pow,
    Complex.sq_norm,Complex.normSq_sub,Complex.normSq_one,Complex.normSq_eq_norm_sq,
    unit_norm,one_pow,one_mul,Complex.conj_re]
  ring

public lemma disk_energy (v : Turn) : ‖velocity disk v.val‖^2 = 1/16 := by
  have e := period_two disk_period (unit_norm v)
  rw [velocity,e.deriv_eq,(((hasDerivAt_id' v.val).div_const 4).const_add (-1)).deriv,
    norm_mul,unit_norm,norm_div]
  norm_num

public lemma main_energy_sum : HasSum (fun v : Turn ↦
    discount 4 v*‖velocity first v.val‖^2) ((zeta 3-1)/(2*zeta 4)) := by
  have j := angle_sum (by decide : 3 ≤ 4) 1
  simp only [mul_one,Complex.one_re] at j
  have e := ((discount_sum (by decide : 3 ≤ 4)).sub j).div_const 2
  have h : (mass 4 - cosine 4)/2 = (zeta 3-1)/(2*zeta 4) := by
    unfold mass cosine
    have p := zeta_pos (by decide : 1 < 4)
    norm_num
    field_simp
    ring
  rw [h] at e
  refine e.congr_fun fun v ↦ ?_
  rw [main_energy]
  ring

public lemma disk_energy_sum : HasSum (fun v : Turn ↦
    discount 4 v*‖velocity disk v.val‖^2) (mass 4/16) := by
  refine ((discount_sum (by decide : 3 ≤ 4)).div_const 16).congr_fun fun v ↦ ?_
  rw [disk_energy]
  ring

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
