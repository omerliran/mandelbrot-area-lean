module

public import MandelbrotArea.RadialSumQuadraticLoss
public import MandelbrotArea.RadialSumQuadraticDisk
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
# The two explicit chart curvatures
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

public lemma cardioid_jets (v : Turn) :
    velocity first v.val = v.val*(1-v.val)/2 ∧
    acceleration first v.val = v.val*(1-2*v.val)/2 := by
  have e := cardioid first_period (unit_norm v)
  have d : deriv Interior.parameter = fun z ↦ 1/2-z/2 := by
    funext z
    apply HasDerivAt.deriv
    refine (((hasDerivAt_id' z).div_const 2).fun_sub
      ((hasDerivAt_pow 2 z).div_const 4)).congr_deriv ?_
    push_cast
    ring
  have a : HasDerivAt (fun z : ℂ ↦ 1/2-z/2) (-1/2) v.val := by
    refine (((hasDerivAt_id' v.val).div_const 2).const_sub (1/2)).congr_deriv ?_
    ring
  simp only [acceleration,velocity,e.deriv_eq,e.deriv.deriv_eq,d,a.deriv]
  constructor <;> ring

public theorem cardioid_pairing (v : Turn) :
    pairing first v.val = 3/4*(1-v.val.re) := by
  have t : v.val*conj v.val = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,unit_norm,one_pow,Complex.ofReal_one]
  have k : acceleration first v.val * conj (velocity first v.val) =
      (3-2*v.val-conj v.val)/4 := by
    rw [(cardioid_jets v).1,(cardioid_jets v).2,map_div₀,map_mul,map_sub,map_one,map_ofNat]
    linear_combination (3-2*v.val-conj v.val+2*v.val*conj v.val)*t/4
  rw [pairing,k]
  norm_num [Complex.mul_re]
  ring

public theorem disk_pairing (v : Turn) : pairing disk v.val = 1/16 := by
  have e := period_two disk_period (unit_norm v)
  have d : deriv (fun z : ℂ ↦ -1+z/4) = fun _ ↦ 1/4 := by
    funext z
    exact (((hasDerivAt_id' z).div_const 4).const_add (-1)).deriv
  rw [pairing,acceleration,velocity,e.deriv_eq,e.deriv.deriv_eq,d,deriv_const,
    mul_zero,add_zero,Complex.mul_conj,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq,norm_mul,unit_norm,norm_div]
  norm_num

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
