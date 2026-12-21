module

public import MandelbrotArea.RadialSumInversionConverge
public import MandelbrotArea.Obstruction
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

/-!
# The area, the radial sum and the exceptional measure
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

public theorem exceptional_sum :
    HasSum (slice difference) (volume.real exceptional) := by
  rw [defect_data]
  exact recover_area residual

public theorem attracting_sum :
    HasSum (slice part) (volume.real attracting - π/16) := by
  rw [attracting_data,area,add_sub_cancel_left,zero]
  exact recover_area others

public theorem mandelbrot_sum :
    HasSum (slice whole) (volume.real MandelbrotArea.M - π/16) := by
  have e := recover_area combined_region
  rw [measureReal_sdiff (disk_in.trans all_subset)
    (component_open disk.property).measurableSet Interior.finite_M,
    Candidate.Four.two_area disk_period] at e
  rw [complete_data]
  exact e

public theorem endpoint :
    MandelbrotArea.F 1 = 15/16 - (∑' n, slice whole n)/π := by
  rw [mandelbrot_sum.tsum_eq,area_endpoint]
  field_simp
  ring

public theorem radial :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) =
      -2*((π/16 + ∑' n, slice part n:ℝ):ℂ) := by
  rw [radial_center_series,attracting_sum.tsum_eq,add_sub_cancel]
  have t : (∑' x : ↑centers × ℕ, centerTerm x.1 x.2) = volume.real attracting :=
    center_series.tsum_eq
  rw [t]

public lemma delta_sub (A B : ℕ → ℝ) (j k : ℕ) :
    delta (fun l ↦ A l-B l) j k = delta A j k - delta B j k := by
  induction j generalizing k with
  | zero => rfl
  | succ j ih => simp only [delta,ih];ring

public theorem order (n : ℕ) :
    0 ≤ slice part n ∧ slice part n ≤ slice whole n ∧
    slice whole n - slice part n = slice difference n := by
  have p := slice_nonneg others n
  have q := slice_nonneg residual n
  rw [← attracting_data] at p
  rw [← defect_data] at q
  have d : slice whole n - slice part n = slice difference n := by
    unfold slice difference
    rw [delta_sub,mul_sub]
  exact ⟨p,sub_nonneg.mp (d.symm ▸ q),d⟩
end Inversion
end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
