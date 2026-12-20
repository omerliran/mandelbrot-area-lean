module

public import MandelbrotArea.RadialSumQuadraticComplexGap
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
# Two unconditional endpoint sums in zeta values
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

public theorem main_endpoint :
    HasSum (fun v ↦ forcedTerm first v-endpointTerm first v)
      ((3/4*((zeta 5-1)/zeta 6)+(zeta 3-1)/(2*zeta 4):ℝ):ℂ) := by
  refine gap_average first main_inheritance main_energy_sum fun v ↦ ?_
  have h : (mirror v).val = conj v.val := rfl
  rw [(cardioid_jets _).1,(cardioid_jets _).1,(cardioid_jets _).2,
    (cardioid_jets _).2,h]
  simp [map_ofNat]

public lemma disk_jets (v : Turn) :
    velocity disk v.val = v.val/4 ∧ acceleration disk v.val = v.val/4 := by
  have e := period_two disk_period (unit_norm v)
  have d : deriv (fun z : ℂ ↦ -1+z/4) = fun _ ↦ 1/4 := by
    funext z
    exact (((hasDerivAt_id' z).div_const 4).const_add (-1)).deriv
  simp only [acceleration,velocity,e.deriv_eq,e.deriv.deriv_eq,d,deriv_const]
  constructor <;> ring

public theorem disk_endpoint :
    HasSum (fun v ↦ forcedTerm disk v-endpointTerm disk v)
      ((mass 6/16+mass 4/16:ℝ):ℂ) := by
  refine gap_average disk disk_inheritance disk_energy_sum fun v ↦ ?_
  have h : (mirror v).val = conj v.val := rfl
  rw [(disk_jets _).1,(disk_jets _).1,(disk_jets _).2,(disk_jets _).2,h]
  simp [map_ofNat]

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
