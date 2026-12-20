module

public import MandelbrotArea.RadialSumQuadraticWindow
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

/-!
# Exact denominator conditions for the extension region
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

variable {v : Turn} {C D : ℝ}

/-- Express the excluded disk on the log plane by its squared inequality.
Using every logarithm eliminates choices along the negative real axis. -/
@[expose] public def region (C D : ℝ) : Set ℂ :=
  ball 0 1 ∪ {x | ∀ L : ℂ, Complex.exp L = x →
    C*L.re < ‖x-1‖ ∧ 2*D*L.re < ‖L‖^2}

@[expose] public def patch (n : ℕ) (v : Turn) : Set ℂ :=
  (fun z ↦ v.val*Complex.exp z) '' ball 0 (window n v)

public lemma patch_real (k : Complex.exp w = v.val*Complex.exp z) :
    w.re = z.re := by
  apply Real.exp_injective
  rw [← Complex.norm_exp,k,norm_mul,unit_norm,one_mul,Complex.norm_exp]

public theorem patch_subset (p : 0 < n) (hc : 0 < C) (hd : 0 < D)
    (e₁ : C ≤ (n:ℝ)*(orderOf v.val:ℝ)^2)
    (e₂ : 16*D ≤ (n:ℝ)*(orderOf v.val:ℝ)) :
    patch n v ⊆ region C D := by
  rintro _ ⟨z,a,rfl⟩
  have e := mem_ball_zero_iff.mp a
  right
  intro L k
  have b := turn_order_pos v
  have s : 0 < window n v := (norm_nonneg _).trans_lt e
  have h : L.re ≤ window n v := by
    rw [patch_real k]
    exact (Complex.re_le_norm _).trans e.le
  constructor
  · refine (mul_le_mul_of_nonneg_left h hc.le).trans_lt ?_
    refine (mul_le_mul_of_nonneg_right e₁ s.le).trans_lt ?_
    rw [window]
    field_simp
    linarith only [window_gap p e]
  · refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*D)).trans_lt ?_
    have u : 2*D ≤ (n:ℝ)*(orderOf v.val:ℝ)/8 := by linarith only [e₂]
    refine (mul_le_mul_of_nonneg_right u s.le).trans_lt ?_
    have y := one_lt_pow₀ (window_log p e k) (show (2:ℕ) ≠ 0 by decide)
    rw [window]
    field_simp
    linarith only [y]

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
