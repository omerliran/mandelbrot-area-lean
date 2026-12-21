module

public import MandelbrotArea.FaberLayersPlace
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
# Simultaneous bounds on finite selections from all layers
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

@[expose] public def charge (n j : ℕ) :=
  (j:ℝ)/degree n * ‖MandelbrotArea.coeff (rest n) j‖^2

@[expose] public def moment (m j : ℕ) := (2*(m:ℝ)+1)*‖value m j‖^2

public lemma degree_pos (n : ℕ) : 0 < degree n := by unfold degree;positivity

public lemma row_bound (n : ℕ) (S : Finset ℕ) :
    ∑ j ∈ S, charge n j ≤ 1 := by
  have u := degree_pos n
  have w := (row_sum n).summable.sum_le_tsum S (fun i _ ↦ by unfold rowCost;positivity)
  rw [(row_sum n).tsum_eq] at w
  have e : 0 ≤ ∫ c in MandelbrotArea.M, density (critical n) c :=
    integral_nonneg fun _ ↦ sq_nonneg _
  apply le_of_mul_le_mul_left _ (show 0 < π*degree n by positivity)
  rw [mul_one,Finset.mul_sum]
  refine le_trans (b:=∑ i ∈ S, rowCost n i) ?_ (w.trans (sub_le_self _ e))
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  rw [charge,rowCost]
  field_simp

public lemma distinct (n : ℕ) (S : Finset (ℕ × ℕ))
    (b : ∀ x ∈ S, x.2 < shift n) :
    InjOn (fun x : ℕ × ℕ ↦ place n x.1 x.2) S := by
  intro x h y e q
  obtain ⟨d,t⟩ := place_inj (b _ h) (b _ e) q
  exact Prod.ext d t

public lemma limit_bound (S : Finset (ℕ × ℕ)) :
    ∀ᶠ n in atTop, ∑ x ∈ S, charge n (place n x.1 x.2) ≤ 1 := by
  filter_upwards [S.eventually_all.mpr fun x _ ↦ shift_top.eventually (eventually_gt_atTop x.2)]
    with n b
  rw [← Finset.sum_image (f:=charge n) (distinct n S b)]
  exact row_bound _ _

public lemma frequency (m j : ℕ) :
    Tendsto (fun n ↦ (place n m j : ℝ)/degree n) atTop (𝓝 (2*(m:ℝ)+1)) := by
  have t : Tendsto degree atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
  have K := (t.const_div_atTop ((j:ℝ) - m - 1)).const_add (2*(m:ℝ)+1)
  rw [add_zero] at K
  apply K.congr'
  filter_upwards with n
  have e : (shift n:ℝ)+1 = 2*degree n := by
    unfold degree
    exact_mod_cast shift_eq n
  have u := degree_pos n
  rw [place,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (Nat.one_le_two_pow),
    Nat.cast_one,← show degree n = ((2^n:ℕ):ℝ) from rfl,show (shift n:ℝ)=2*degree n-1 by
      linarith only [e]]
  field_simp
  ring
end Layers
end
end MandelbrotArea.Faber
