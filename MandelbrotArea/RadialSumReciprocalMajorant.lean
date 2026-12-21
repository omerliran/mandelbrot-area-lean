module

public import MandelbrotArea.RadialSumReciprocalTangent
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
# Fourier bound and the quadratic error relative to the Cayley transform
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

public theorem nonnegative (e : Edge) (h : z ∈ ball (0:ℂ) 1) :
    0 ≤ (normalized e z).re := by
  have u := mem_ball_zero_iff.mp (value_inside e h)
  have b := Complex.re_le_norm (e.2.val * value e z)
  rw [norm_mul, unit_norm, one_mul] at b
  rw [normalized,← Complex.ofReal_inv,Complex.re_ofReal_mul,Complex.sub_re,Complex.one_re]
  exact mul_nonneg (inv_nonneg.mpr (ratio_positive e.2).le) (sub_nonneg.mpr (b.trans u.le))

public theorem norm_coefficient (U : ↑components) (v : Turn) (l : 0 < j) :
    ‖coeff (normalized (U,v)) j‖ ≤ 4 := by
  have a := disk_caratheodory (regular (U,v)) (fun _ ↦ nonnegative _) l
  have h := branch_contact U v
  have b := transition_bound h (mem_ball_self one_pos)
  rw [norm_zero,sub_zero,one_mul,sub_zero,norm_one,mul_one] at b
  have c := ((Complex.re_le_norm _).trans (smaller U v (mem_ball_self one_pos))).trans b
  linarith only [a,c]

public theorem pointwise_gap (U : ↑components) (v : Turn) (h : z ∈ ball (0:ℂ) 1) :
    ‖transition v (parentBranch U v) z - normalized (U,v) z‖ ≤
      ratio v/2*‖transition v (parentBranch U v) z‖^2 := by
  let T := transition v (parentBranch U v) z
  let S := normalized (U,v) z
  have e : T-S = (ratio v:ℂ)/2*T*S := by
    have y : (1+(ratio v:ℂ)/2*T)*S = T := compare U v h
    linear_combination -y
  have t := ratio_positive v
  rw [e,norm_mul,norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg t.le,
    Complex.norm_two,sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (smaller U v h) (by positivity)

end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
