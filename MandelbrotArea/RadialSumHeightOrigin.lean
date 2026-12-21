module

public import MandelbrotArea.RadialSumHeightIntegral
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

/-!
# Sharp origin and radial bounds for the detector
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

public lemma origin_disk (e : Edge) :
    ‖height e 0‖^2 ≤ 2*ratio e.2*(height e 0).re := by
  have h := julia_log e (mem_ball_self one_pos)
  rw [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,one_mul,zero_sub,norm_neg,
    norm_one,one_pow,mul_one] at h
  have y := mul_le_mul_of_nonneg_left h (ratio_positive e.2).le
  rw [← mul_assoc,ratio_inverse,one_mul] at y
  linarith only [y]

public lemma origin (e : Edge) (u : 0 < s) :
    (detector e s 0).re ≤ 2*ratio e.2/(s+2*ratio e.2) := by
  have v := (height_strip e (mem_ball_self one_pos)).1
  have d := (Complex.re_le_norm _).trans (log_cap e)
  have h := origin_disk e
  have p := ratio_positive e.2
  have y := level u v
  have i : ‖(s:ℂ)+height e 0‖^2 =
      s^2+‖height e 0‖^2+2*s*(height e 0).re := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_add,Complex.normSq_ofReal,
      Complex.re_ofReal_mul,Complex.conj_re,Complex.normSq_eq_norm_sq]
    ring
  unfold detector
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr (denom u v)))
  linear_combination (s+2*ratio e.2)/2 * y + (s-2*ratio e.2)/2 * i +
    s * h + s^2 * d

public lemma excursion_radius (e : Edge) (h : z ∈ ball (0:ℂ) 1) :
    (1-‖z‖)*‖height e z‖ ≤ 2*ratio e.2*(1+‖z‖) := by
  have l := (height_strip e h).1
  have b := ratio_positive e.2
  have y := mul_le_mul_of_nonneg_left (julia_log e h) b.le
  rw [← mul_assoc, mul_left_comm (ratio e.2),ratio_inverse,mul_one] at y
  have a := (norm_sub_le z 1)
  rw [norm_one,add_comm] at a
  have g := mul_le_mul (Complex.re_le_norm (height e z)) (pow_le_pow_left₀ (norm_nonneg _) a 2)
    (sq_nonneg _) (norm_nonneg _)
  apply le_of_mul_le_mul_right _
    (mul_pos (add_pos_of_pos_of_nonneg one_pos (norm_nonneg z))
      (l.trans_le (Complex.re_le_norm (height e z))))
  linarith only [y,mul_le_mul_of_nonneg_left g b.le]

end Spread
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
