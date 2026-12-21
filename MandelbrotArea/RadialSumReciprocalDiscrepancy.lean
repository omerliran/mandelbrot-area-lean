module

public import MandelbrotArea.RadialSumReciprocalConvolution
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
# An effective comparison to the actual child coefficients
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

/-- This comparison is valid for every order with no collar condition. -/
public theorem coefficient_gap (U : ↑components) (v : Turn) (l : 0 < j) :
    ‖coeff (transition v (parentBranch U v)) j - coeff (normalized (U,v)) j‖ ≤
      8*ratio v*j := by
  let T := transition v (parentBranch U v)
  let S := normalized (U,v)
  have a := (transition_analytic (branch_contact U v)) 0 (mem_ball_self one_pos)
  have b := regular (U,v) 0 (mem_ball_self one_pos)
  have c : AnalyticAt ℂ (fun z ↦ T z*S z) 0 := a.mul b
  have g : (fun z ↦ T z-S z) =ᶠ[𝓝 0] fun z ↦ ((ratio v:ℂ)/2)*(T z*S z) := by
    filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with z e
    have m : (1+(ratio v:ℂ)/2*T z)*S z = T z := compare U v e
    linear_combination -m
  have k := coeff_congr g j
  rw [coefficient_sub a b,coefficient_scale c,coeff_mul a b] at k
  have t := ratio_positive v
  have u := cayley_start U v
  have h := convolution u.1 u.2 (fun _ ↦ transition_coeff (branch_contact U v))
    (fun _ ↦ norm_coefficient U v) l
  rw [k,norm_mul,norm_div,Complex.norm_two,Complex.norm_real,Real.norm_of_nonneg t.le]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ratio v/2)).trans_eq (by ring)

@[expose] public def linear (U : ↑components) (v : Turn) (j : ℕ) :=
  (ratio v:ℂ)*velocity U v.val * coeff (normalized (U,v)) j

public theorem discrepancy (g : BoundedCollar U δ M) (l : 0 < j)
    (d : 16*(j:ℝ)*ratio v ≤ δ) :
    ‖coeff (extended (target (U,v))) j - linear U v j‖ ≤ 168*M*j*ratio v^2 := by
  apply le_trans (norm_sub_le_norm_sub_add_norm_sub _ (predicted U v (parentBranch U v) j) _)
  apply le_trans (add_le_add_left (Quadratic.discrepancy (branch_contact U v) g l d) _)
  have t := ratio_positive v
  have m := g.positive
  rw [predicted,linear,← mul_sub,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg t.le]
  have k := mul_le_mul (mul_le_mul_of_nonneg_left (g.speed v) t.le)
    (coefficient_gap U v l) (norm_nonneg _) (by positivity)
  linarith only [k]

end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
