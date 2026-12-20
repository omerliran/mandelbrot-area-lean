module

public import MandelbrotArea.RadialSumQuadraticIndex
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
# A fixed total for the real parts of the Cayley transforms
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

open Susceptibility Polynomial
variable {v : Turn} {a₀ b₀ : ℂ}

@[expose] public def kernel (w : ℂ) : ℝ := ((w+1)/(w-1)).re

public lemma kernel_nonneg (h : 1 ≤ ‖w‖) : 0 ≤ kernel w := by
  rw [kernel,half_real,norm_one]
  exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ zero_le_one h _)) (sq_nonneg _)

public lemma kernel_formula (h : w ≠ 1) : kernel w = 1+2*((w-1)⁻¹).re := by
  have u : (w+1)/(w-1) = 1+2*(w-1)⁻¹ := by
    have p := sub_ne_zero.mpr h
    field_simp
    ring
  rw [kernel,u,Complex.add_re,Complex.one_re,Complex.mul_re]
  norm_num

public theorem kernel_sum (t : c ∈ attracting) (u : 0 < n) :
    ∑ z ∈ fixed c n, kernel (mulAt c z n) = (2:ℝ)^n := by
  have g (z) (h : z ∈ fixed c n) : mulAt c z n ≠ 1 := by
    intro a
    have e := (state _ _ _).1.trans ((fixed_iff u).mp h)
    obtain _|n := n
    · omega
    exact disjoint_neutral t (mem_iUnion.mpr ⟨n,z,e,show ‖mulAt c z _‖ = 1 by rw [a,norm_one]⟩)
  rw [Finset.sum_congr rfl (fun z h ↦ kernel_formula (g z h)),Finset.sum_add_distrib,
    Finset.sum_const,count_inside t u,nsmul_eq_mul,mul_one,← Finset.mul_sum,
    ← Complex.re_sum,index_inside t u,Complex.zero_re,mul_zero,add_zero]
  norm_cast

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
