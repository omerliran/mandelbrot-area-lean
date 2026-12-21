module

public import MandelbrotArea.RadialSumSatelliteRates
public import MandelbrotArea.RadialSumAnnulusJulia
public import MandelbrotArea.SurgeryMean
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
# A positive harmonic majorant for a multiplier excursion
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

/-- Compress a positive-real-part function into the disk of
diameter [0,1]. Its real part detects the modulus threshold s. -/
@[expose] public def gate (s : ℝ) (w : ℂ) := w/((s:ℂ)+w)

public lemma denom (u : 0 < s) (v : 0 < w.re) : (s:ℂ)+w ≠ 0 := by
  intro eq
  have q := congrArg Complex.re eq
  rw [Complex.add_re,Complex.ofReal_re,Complex.zero_re] at q
  exact (add_pos u v).ne' q

public lemma scale (_u : 0 < s) (v : 0 < w.re) :
    s ≤ ‖(s:ℂ)+w‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.add_re,Complex.ofReal_re]
  exact le_add_of_nonneg_right v.le

public lemma unit (u : 0 < s) (v : 0 < w.re) : ‖gate s w‖ ≤ 1 := by
  unfold gate
  rw [norm_div,div_le_one (norm_pos_iff.mpr (denom u v))]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,Complex.normSq_add]
  simp only [Complex.normSq_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,zero_mul,sub_zero]
  linarith only [sq_nonneg s,mul_pos u v]

public lemma level (u : 0 < s) (v : 0 < w.re) :
    2*(gate s w).re*‖(s:ℂ)+w‖^2 = ‖w‖^2-s^2+‖(s:ℂ)+w‖^2 := by
  have p := norm_pos_iff.mpr (denom u v)
  rw [gate,Complex.div_re,Complex.normSq_eq_norm_sq,Complex.add_re,Complex.ofReal_re,
    Complex.add_im,Complex.ofReal_im]
  rw [← add_div,mul_assoc,div_mul_cancel₀ _ (pow_ne_zero 2 p.ne')]
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,Complex.normSq_add]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,zero_mul,sub_zero,Complex.normSq_apply]
  ring

public lemma positive (u : 0 < s) (v : 0 < w.re) : 0 ≤ (gate s w).re := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr (denom u v)))
  linarith only [level u v,sq_nonneg ‖w‖,pow_le_pow_left₀ u.le (scale u v) 2]

public lemma detects (u : 0 < s) (v : 0 < w.re) (l : s ≤ ‖w‖) :
    1 ≤ 2*(gate s w).re := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr (denom u v)))
  linarith only [level u v,pow_le_pow_left₀ u.le l 2]

end Spread
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
