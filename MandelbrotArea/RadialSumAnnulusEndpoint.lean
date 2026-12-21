module

public import MandelbrotArea.RadialSumAnnulusTest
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
# The unweighted radial sum from positive inverse moments alone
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

/-- Every Taylor series on the input side has a positive inverse power.
At step n only the first n such series can occur. -/
@[expose] public def data (k : ℕ) : ℝ := if k = 0 then 0 else ∑' x, row k x

@[expose] public def estimate (n : ℕ) := π/16 + extract data n

public lemma estimate_eq (n : ℕ) : estimate n = π/16 + extract moment n := by
  unfold estimate
  rw [extract_congr (F:=data) (G:=moment) (n:=n)
    (fun i h _ ↦ by rw [data,ite_eq_right h.ne',(total _).tsum_eq])]

public theorem exact_remainder (n : ℕ) :
    volume.real attracting - estimate n = mix moment n 0 / wave 0 n := by
  have u := origin_pos n
  rw [area,estimate_eq,extract,first_row moment n]
  field_simp
  ring

public theorem rate (n : ℕ) :
    |volume.real attracting - estimate n| ≤
      2*(11/13:ℝ)^n*(volume.real attracting - π/16) := by
  rw [exact_remainder,abs_div,abs_of_pos (origin_pos n),area,add_sub_cancel_left]
  rw [div_eq_inv_mul,← one_div]
  exact mul_le_mul (wave_error _) (mix_bound n) (abs_nonneg _) (by positivity)

public theorem endpoint : Tendsto estimate atTop (𝓝 (volume.real attracting)) := by
  have a := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 11/13) (by norm_num : (11:ℝ)/13 < 1)
  have b := (a.const_mul 2).mul_const (volume.real attracting - π/16)
  rw [mul_zero,zero_mul] at b
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ by
    rw [Real.dist_eq,abs_sub_comm]; exact rate n) b

public theorem radial :
    Tendsto (fun n ↦ -2*(estimate n:ℂ)) atTop
      (𝓝 (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w)) := by
  rw [radial_center_series]
  have t : (∑' x : ↑centers × ℕ, centerTerm x.1 x.2) = volume.real attracting :=
    center_series.tsum_eq
  rw [t]
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp endpoint).const_mul _

end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
