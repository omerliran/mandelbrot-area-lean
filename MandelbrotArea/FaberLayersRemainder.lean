module

public import MandelbrotArea.FaberLayersRows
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
# A bound on the normalized derivative moment of the parameter set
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

@[expose] public def internal (n : ℕ) :=
  (∫ c in MandelbrotArea.M, density (critical n) c)/(π*degree n)

public lemma internal_nonneg (n : ℕ) : 0 ≤ internal n :=
  div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (mul_nonneg Real.pi_pos.le (degree_pos n).le)

public lemma exact_cost (n : ℕ) : HasSum (charge n) (1 - internal n) := by
  have p := degree_pos n
  have w := (row_sum n).div_const (π*degree n)
  rw [sub_div,div_self (by positivity)] at w
  apply w.congr_fun
  intro i
  rw [rowCost,charge]
  field_simp

public theorem captured (S : Finset (ℕ × ℕ)) :
    Tendsto (fun n ↦ ∑ x ∈ S, charge n (place n x.1 x.2))
      atTop (𝓝 (∑ x ∈ S, weights x)) :=
  tendsto_finsetSum S fun x _ ↦ charge_limit (limit x.1) x.2

public lemma gap_bound (S : Finset (ℕ × ℕ)) :
    ∀ᶠ n in atTop, internal n + ∑ x ∈ S, charge n (place n x.1 x.2) ≤ 1 := by
  filter_upwards [S.eventually_all.mpr fun x _ ↦ shift_top.eventually (eventually_gt_atTop x.2)]
    with n b
  rw [← Finset.sum_image (f:=charge n) (distinct n S b),add_comm,← le_sub_iff_add_le]
  rw [← (exact_cost n).tsum_eq]
  exact (exact_cost n).summable.sum_le_tsum _ fun _ _ ↦ by unfold charge degree;positivity

public theorem upper_bound (h : 0 < r) :
    ∀ᶠ n in atTop, internal n < 1-total+r := by
  have u : Tendsto (fun S : Finset (ℕ × ℕ) ↦ ∑ x ∈ S, weights x) atTop (𝓝 total) :=
    summable_weights.hasSum
  obtain ⟨S,s⟩ := (u.eventually (lt_mem_nhds (sub_lt_self total h))).exists
  filter_upwards [(captured S).eventually (lt_mem_nhds s),gap_bound S] with n a b
  linarith only [a,b]

public theorem saturated (h : total = 1) : Tendsto internal atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · exact fun a l ↦ Eventually.of_forall fun n ↦ l.trans_le (internal_nonneg n)
  intro a l
  simpa only [h,sub_self,zero_add] using upper_bound l
end Layers
end
end MandelbrotArea.Faber
