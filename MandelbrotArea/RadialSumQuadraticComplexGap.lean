module

public import MandelbrotArea.RadialSumQuadraticEnergySum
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
# Complex evaluation from conjugate symmetry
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

public lemma symmetric_average {G : Turn → ℂ} (h : Summable G)
    (j : ∀ v, G (mirror v) = conj (G v))
    (d : HasSum (fun v ↦ (G v).re) B) : HasSum G (B:ℂ) := by
  have u : HasSum (fun v ↦ conj (G v)) (∑' v, G v) :=
    (mirror.hasSum_iff.mpr h.hasSum).congr_fun (fun v ↦ (j v).symm)
  have v := congrArg Complex.im (h.hasSum.unique (Complex.hasSum_conj.mp u))
  rw [Complex.conj_im] at v
  apply h.hasSum_iff.mpr
  exact Complex.ext ((Complex.hasSum_re h.hasSum).unique d) (by
    rw [Complex.ofReal_im]; linarith only [v])

public lemma gap_average (U : ↑components) {x y : ℝ}
    (h : HasSum (inheritedBend U) x)
    (t : HasSum (fun v : Turn ↦ discount 4 v*‖velocity U v.val‖^2) y)
    (j : ∀ v : Turn, velocity U (mirror v).val = conj (velocity U v.val) ∧
      acceleration U (mirror v).val = conj (acceleration U v.val)) :
    HasSum (fun v ↦ forcedTerm U v-endpointTerm U v) ((x+y:ℝ):ℂ) := by
  refine symmetric_average (endpoint_difference U) ?_
    ((h.add t).congr_fun (fun v ↦ real_difference U v))
  intro v
  have k (p : ℕ) : discount p (mirror v) = discount p v := by
    change 1/(orderOf (conj v.val):ℝ)^p = _
    rw [mirror_order,discount]
  rw [endpoint_identity,endpoint_identity,k,k,(j v).1,(j v).2]
  simp only [map_add,map_mul,Complex.conj_ofReal,Complex.norm_conj]

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
