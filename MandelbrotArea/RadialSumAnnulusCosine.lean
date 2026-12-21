module

public import MandelbrotArea.RadialSumAnnulusRows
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
import Mathlib.Analysis.Complex.HasPrimitives
/-!
# Chebyshev test functions on the known weight interval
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

/-- Chebyshev polynomials shifted from [−1,1] to [1/144,1]. -/
@[expose] public def axis (x : ℝ) := 145/143 - (288/143)*x

@[expose] public def wave (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => axis x
  | n+2 => 2 * axis x * wave x (n+1) - wave x n

public lemma wave_cos (e : Real.cos y = axis x) (n : ℕ) :
    wave x n = Real.cos (n*y) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [wave]
  | one => simp [wave,e]
  | more n u v =>
    rw [wave,v,u,← e]
    push_cast
    rw [show ((n:ℝ)+2)*y = ((n:ℝ)+1)*y+y by ring,
      show (n:ℝ)*y = ((n:ℝ)+1)*y-y by ring,Real.cos_add,Real.cos_sub]
    ring

public theorem wave_inside (l : 1/144 ≤ x) (r : x ≤ 1) (n : ℕ) :
    |wave x n| ≤ 1 := by
  have a : -1 ≤ axis x := by unfold axis; linarith only [r]
  have b : axis x ≤ 1 := by unfold axis; linarith only [l]
  rw [wave_cos (Real.cos_arccos a b)]
  exact Real.abs_cos_le_one _

public theorem wave_origin (n : ℕ) :
    wave 0 n = ((13/11:ℝ)^n+(11/13:ℝ)^n)/2 := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [wave]
  | one => norm_num [wave,axis]
  | more n u v =>
    rw [wave,u,v,axis,pow_succ,pow_succ ((11/13:ℝ)) (n+1)]
    ring

public lemma origin_pos (n : ℕ) : 0 < wave 0 n := by
  rw [wave_origin]
  positivity

public theorem wave_error (n : ℕ) :
    1 / wave 0 n ≤ 2*(11/13:ℝ)^n := by
  rw [div_le_iff₀ (origin_pos _),wave_origin]
  have e : (11/13:ℝ)^n*(13/11:ℝ)^n = 1 := by rw [← mul_pow]; norm_num
  nlinarith only [e,sq_nonneg ((11/13:ℝ)^n)]

end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
