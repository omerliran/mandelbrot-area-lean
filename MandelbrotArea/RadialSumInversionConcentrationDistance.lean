module

public import MandelbrotArea.RadialSumInversionConcentrationLoss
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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Comparing a root factor at two points of the unit disk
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
namespace Moments
variable {l : ℕ} {w₀ : ℝ}
namespace Inversion
open Passage
variable {E Y₀ : Set ℂ} {u v₁ : ℂ → ℂ} {J P₀ : ℝ}

namespace Concentration
variable {P₁ : Polynomial ℂ} {Z₁ : Set ℂ}

public lemma distance (h : 0 < t) (e : z ≠ a) :
    t*Real.exp (-loss t a z) ≤ ‖z-a‖^2 := by
  have p := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr e))
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_comm]
  exact (div_le_iff₀ p).mp ((Real.log_le_iff_le_exp (div_pos h p)).mp (le_max_right _ _))

public lemma compare (h : 0 < t) (e : z ≠ a) (u : ‖z‖ ≤ 1) (v : ‖w‖ ≤ 1) :
    ‖w-a‖^2*(t/(2+Real.sqrt t)^2)*Real.exp (-loss t a z) ≤ ‖z-a‖^2 := by
  let r := Real.sqrt (t*Real.exp (-loss t a z))
  have b : r ≤ ‖z-a‖ := (Real.sqrt_le_iff.mpr ⟨norm_nonneg _,distance h e⟩)
  have H : r ≤ Real.sqrt t := Real.sqrt_le_sqrt
    (mul_le_of_le_one_right h.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (loss_nn _ _ _))))
  have q : ‖w-a‖ ≤ 2 + ‖z-a‖ := by
    calc
      _ = ‖w-z+(z-a)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖w-z‖ + ‖z-a‖ := norm_add_le _ _
      _ ≤ 2 + ‖z-a‖ := by linarith [norm_sub_le w z]
  have i : 0 ≤ r := Real.sqrt_nonneg _
  have c : ‖w-a‖ * r ≤ ‖z-a‖*(2+Real.sqrt t) := by
    calc
      _ ≤ (2 + ‖z-a‖)*r := by gcongr
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left H (norm_nonneg (z-a))]
  have p := pow_le_pow_left₀ (by positivity) c 2
  simp only [mul_pow,show r^2 = _ from Real.sq_sqrt
    (show 0 ≤ t*Real.exp (-loss t a z) by positivity)] at p
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc]
  exact p
end Concentration
end Inversion
end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
