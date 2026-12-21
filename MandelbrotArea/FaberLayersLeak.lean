module

public import MandelbrotArea.FaberLayersEnergy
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
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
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
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

public import Ray.Multibrot.Tail
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# All earlier layers contribute vanishing mass to each moving block
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ} {A : ℂ →L[ℝ] ℂ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
open Periods (critical critical_entire)
open Finset (range)
open Block
namespace Layers

open PowerSeries
local notation "cf" => PowerSeries.coeff
local notation "PS" => PowerSeries ℂ
variable {U V W G H : PS} {u₀ v₀ : ℕ → PS} {p q L t : ℕ}

variable {𝕜 𝕝 : Type} [CommRing 𝕜] [CommRing 𝕝]

@[expose] public def size (m : ℕ) := ∑' j, ‖value m j‖^2
@[expose] public def running (m l : ℕ) := ∑ j ∈ range l, ‖value m j‖^2
@[expose] public def leak (n m j : ℕ) :=
  ∑ i ∈ range m, value i ((m-i)*shift n+j)

public lemma size_sum (m : ℕ) : Summable (fun j ↦ ‖value m j‖^2) :=
  ((summable_prod_of_nonneg (f:=squareNorm) (fun _ ↦ sq_nonneg _)).mp summable_values).1 m

public lemma running_limit (m : ℕ) : Tendsto (running m) atTop (𝓝 (size m)) :=
  (size_sum m).hasSum.tendsto_sum_nat

public lemma remainder (i m : ℕ) (h : i < m) :
    Tendsto (fun n ↦ ∑ j ∈ range (shift n), ‖value i ((m-i)*shift n+j)‖^2)
      atTop (𝓝 0) := by
  have t : Tendsto (fun n ↦ (m-i)*shift n) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt h)) shift_top
  have u : Tendsto (fun n ↦ (m-i)*shift n+shift n) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ Nat.le_add_right ..) t
  have w := ((running_limit i).comp u).sub ((running_limit i).comp t)
  rw [sub_self] at w
  refine w.congr' (Eventually.of_forall fun n ↦ ?_)
  rw [Function.comp_apply,Function.comp_apply,running,running,
    Finset.sum_range_add,add_sub_cancel_left]

public lemma leak_point (n m j : ℕ) :
    ‖leak n m j‖^2 ≤ (m:ℝ)*∑ i ∈ range m, ‖value i ((m-i)*shift n+j)‖^2 := by
  unfold leak
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (range m) (fun _ ↦ (1:ℝ))
    (fun i ↦ ‖value i ((m-i)*shift n+j)‖)

public lemma leak_limit (m : ℕ) :
    Tendsto (fun n ↦ ∑ j ∈ range (shift n), ‖leak n m j‖^2) atTop (𝓝 0) := by
  have h := (tendsto_finsetSum (range m) fun i t ↦ remainder i m
    (Finset.mem_range.mp t)).const_mul (m:ℝ)
  rw [Finset.sum_const_zero,mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
  · exact fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  intro n
  dsimp only
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ leak_point n m j
end Layers
end
end MandelbrotArea.Faber
