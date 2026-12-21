module

public import MandelbrotArea.RadialSumContactDisk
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
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

import Mathlib.Analysis.Complex.Poisson
/-!
# Cumulative logarithm and threshold bounds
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

variable {v : Turn} {Z L H : ℂ → ℂ} {t δ M : ℝ}

namespace Reciprocal
open scoped ENNReal
variable {ι : Type} {Y : ι → ℂ → ℂ} {I : Finset ι} {S D : Set ℂ} {A C : ℝ}
open TracePair TracePair.Moving

variable {P : ℕ → Set ℂ} {W : ι → ℕ → Set ℂ}

namespace Spread
variable {Q K B₀ E J T₀ : ℝ} {v' : Turn}

variable {e : Edge} {h g₀ : ℂ → ℂ}

namespace Prefix
variable {u : ℝ}

public theorem transfer (e : Edge) (a : AnalyticOnNhd ℂ g (ball 0 1))
    (p : ∀ z ∈ ball (0:ℂ) 1, ‖g z‖ ≤ M*‖height e z‖) :
    Summable (fun j ↦ ‖cumulative g j‖^2) ∧
    (∑' j, ‖cumulative g j‖^2) ≤
      M^2*Renorm.Packing.constant*period e.1/2*discount 3 e.2 := by
  have m : 0 < orderOf e.2.val := zero_lt_one.trans e.2.property
  have y (z : ℂ) (h : z ∈ ball (0:ℂ) 1) :
      ‖g z‖^2 ≤ (M^2*Renorm.Packing.constant*period e.1/(orderOf e.2.val:ℝ))*(height e z).re := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (p z h) 2).trans
    rw [mul_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linear_combination M^2 * log_disk e h
  have w := log_total e a y
  apply And.intro w.1
  apply w.2.trans_eq
  unfold ratio discount
  field_simp

public theorem logarithm (e : Edge) :
    Summable (fun j ↦ ‖cumulative (height e) j‖^2) ∧
    (∑' j, ‖cumulative (height e) j‖^2) ≤
      Renorm.Packing.constant*period e.1/2*discount 3 e.2 := by
  simpa only [one_pow,one_mul] using transfer e (height_analytic e) (M:=1)
    (fun z _ ↦ le_of_eq (one_mul ‖height e z‖).symm)

public lemma gate_square (u : 0 < s) (v : 0 < w.re) :
    ‖gate s w‖^2 ≤ (gate s w).re := by
  have d := norm_pos_iff.mpr (denom u v)
  have h := level u v
  have a : ‖(s:ℂ)+w‖^2 = s^2+‖w‖^2+2*s*w.re := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_add,Complex.normSq_ofReal,
      Complex.re_ofReal_mul,Complex.conj_re,Complex.normSq_eq_norm_sq]
    ring
  rw [show ‖gate s w‖ = ‖w‖/‖(s:ℂ)+w‖ from norm_div _ _,div_pow,
    div_le_iff₀ (sq_pos_of_pos d)]
  linarith only [a,h,mul_pos u v]

public theorem detector_bound (e : Edge) (u : 0 < s) :
    Summable (fun j ↦ ‖cumulative (detector e s) j‖^2) ∧
      (∑' j, ‖cumulative (detector e s) j‖^2) ≤ ratio e.2/(2*s) := by
  have r := height_root e
  have a : AnalyticAt ℂ (fun z ↦ (s:ℂ)+height e z) 1 := analyticAt_const.add r.2.1
  have n : (s:ℂ)+height e 1 ≠ 0 := by rw [r.1,add_zero]; exact_mod_cast u.ne'
  have t := total (analytic_detector e u) (analytic_detector e u)
    (fun _ m ↦ gate_square u (height_strip _ m).1) (r.2.1.div a n) (by simp [detector,gate,r.1])
  have h : deriv (detector e s) 1 = -↑(ratio e.2/s) := by
    have j := (r.2.1.differentiableAt.hasDerivAt.div a.differentiableAt.hasDerivAt n).deriv
    rw [show deriv (detector e s) 1 = _ from j,r.2.2,r.1,Complex.ofReal_div,add_zero,zero_mul,sub_zero]
    have q : (s:ℂ) ≠ 0 := by exact_mod_cast u.ne'
    field_simp
  rw [h,Complex.neg_re,Complex.ofReal_re,neg_neg] at t
  exact ⟨t.1,t.2.trans_eq (by ring)⟩

end Prefix
end Spread
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
