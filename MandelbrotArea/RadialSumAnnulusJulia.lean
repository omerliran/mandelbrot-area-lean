module

public import MandelbrotArea.RadialSumAnnulusProbe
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

import Mathlib.MeasureTheory.Constructions.HaarToSphere
/-!
# Julia estimate in the logarithmic coordinate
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
variable {φ : ℂ → ℝ≥0∞} {G : ι → ℂ → ℂ}

public lemma probe_square (e : Edge) (z : ℂ) (n : ℕ) :
    ‖probe e n z‖^2-1 =
      ‖height e z‖^2/((n:ℝ)^2)^2 + 2*(height e z).re/(n:ℝ)^2 := by
  rw [probe,← Complex.normSq_eq_norm_sq,Complex.normSq_add,Complex.normSq_one,
    Complex.normSq_eq_norm_sq,norm_div,norm_pow,Complex.norm_natCast,div_pow,one_mul,
    Complex.conj_re,← Complex.ofReal_natCast,← Complex.ofReal_pow,Complex.div_ofReal_re]
  ring

public lemma probe_bound (e : Edge) (h : z ∈ ball (0:ℂ) 1) (l : 0 < n) :
    (1-‖z‖^2)*(orderOf e.2.val:ℝ)^2*‖height e z‖^2 ≤
      (‖height e z‖^2/(n:ℝ)^2 + 2*(height e z).re)*‖z-1‖^2 := by
  have y := (probe_repels e l).julia h
  rw [probe_square,probe,add_sub_cancel_left,norm_div,norm_pow,Complex.norm_natCast,
    Nat.cast_mul] at y
  field_simp at y ⊢
  linarith only [y]

public theorem julia_log (e : Edge) (h : z ∈ ball (0:ℂ) 1) :
    (1-‖z‖^2)*(orderOf e.2.val:ℝ)^2*‖height e z‖^2 ≤
      2*(height e z).re*‖z-1‖^2 := by
  have k : Tendsto (fun n : ℕ ↦ (n:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have y := ((tendsto_const_nhds (x:=‖height e z‖^2)).div_atTop k).add_const (2*(height e z).re)
  rw [zero_add] at y
  exact ge_of_tendsto (y.mul_const (‖z-1‖^2))
    ((eventually_gt_atTop 0).mono (fun _ l ↦ probe_bound e h l))

public theorem log_cap (e : Edge) : ‖height e 0‖ ≤ 2*ratio e.2 := by
  have h := julia_log e (mem_ball_self one_pos)
  rw [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,one_mul,zero_sub,norm_neg,
    norm_one,one_pow,mul_one] at h
  have t := ratio_positive e.2
  have y := mul_le_mul_of_nonneg_left h t.le
  rw [← mul_assoc,ratio_inverse,one_mul] at y
  by_cases m : height e 0 = 0
  · rw [m,norm_zero]
    positivity
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr m)
  linarith only [y,mul_le_mul_of_nonneg_left (Complex.re_le_norm (height e 0)) t.le]

public theorem height_coefficient (e : Edge) (l : 0 < j) :
    ‖coeff (height e) j‖ ≤ 4*ratio e.2 := by
  have h := disk_caratheodory (height_analytic e) (fun _ m ↦ (height_strip _ m).1.le) l
  linarith only [h,Complex.re_le_norm (height e 0),log_cap e]

end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
