module

public import MandelbrotArea.RadialSumQuadraticGapTail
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
# Vanishing of the child areas beyond large denominators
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

public lemma offspring_small (U : ↑components) (p : 0 < x) :
    ∀ᶠ q : ℕ in atTop, ∀ S : Finset Turn, (∀ v ∈ S, q < orderOf v.val) →
      offspring U S < x := by
  have h : Summable fun v : Turn ↦ volume.real (target (U,v)).val :=
    component_total.summable.comp_injective (i:=fun v : Turn ↦ target (U,v))
      (fun _ _ e ↦ congrArg Prod.snd (distinct e))
  obtain ⟨T,t⟩ := h.vanishing (gt_mem_nhds p)
  filter_upwards [eventually_ge_atTop (T.sup fun v ↦ orderOf v.val)] with q l S a
  apply t
  exact Finset.disjoint_left.mpr fun v y u ↦
    (a v y).not_ge ((Finset.le_sup (f:=fun v ↦ orderOf v.val) u).trans l)

public lemma variable_area (U : ↑components) (h : 0 < M) (p : 0 < x) :
    ∀ᶠ q : ℕ in atTop, ∀ S : Finset Turn, (∀ v ∈ S, q < orderOf v.val) →
      M*Real.sqrt (offspring U S/π) < x := by
  filter_upwards [offspring_small U (by positivity : 0 < (x/M)^2*π)] with q e S a
  rw [mul_comm,← lt_div_iff₀ h]
  exact (Real.sqrt_lt' (by positivity)).mpr ((div_lt_iff₀ Real.pi_pos).mpr (e S a))

public lemma power_area (M : ℝ) :
    Tendsto (fun q : ℕ ↦ (q:ℝ)*(M^2*(1/(4*(q:ℝ)^4)+1/(2*(q:ℝ)^2)))) atTop (𝓝 0) := by
  have y := tendsto_natCast_atTop_atTop (R:=ℝ)
  have t := ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp y).const_mul_atTop
    (show (0:ℝ) < 4 by norm_num)
  have d := y.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  have a := ((tendsto_const_nhds (x:=M^2)).div_atTop t).add
    ((tendsto_const_nhds (x:=M^2)).div_atTop d)
  rw [zero_add] at a
  refine a.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with q e
  simp only [comp_apply]
  field_simp

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
