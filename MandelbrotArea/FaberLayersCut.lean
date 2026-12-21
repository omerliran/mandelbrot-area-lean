module

public import MandelbrotArea.FaberLayersTable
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
# Exact control of the omitted part of a finite square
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

public lemma omitted (n L : ℕ) :
    X^(L*shift n) ∣ (part n L)^2-∑ m ∈ range L, conv (piece n) m := by
  unfold part conv
  rw [pow_two,Finset.sum_mul,Finset.sum_range_diag_flip L
    (fun i j ↦ piece n i * piece n j),← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i l
  have b := Finset.mem_range.mp l
  rw [Finset.mul_sum]
  let F (j) := piece n i * piece n j
  have e : (∑ k ∈ range L, F k) - (∑ k ∈ range (L-i), F k) =
      ∑ k ∈ range i, F (L-i+k) := by
    have H := Finset.sum_range_add F (L-i) i
    rw [Nat.sub_add_cancel b.le] at H
    rw [H,add_sub_cancel_left]
  rw [e]
  apply Finset.dvd_sum
  intro k _
  unfold F piece
  rw [mul_mul_mul_comm,← pow_add,← Nat.add_mul]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (Nat.mul_le_mul_right _ (by omega))) _

public lemma evens (u : ℕ → 𝕜) (L : ℕ) :
    (∑ m ∈ range (2*L), if 2 ∣ m then u (m/2) else 0) =
    ∑ i ∈ range L, u i := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih,
      Finset.sum_range_succ,ite_eq_left (by omega),ite_eq_right (by omega),
      show 2*L/2 = L by omega,add_zero]

public lemma paired (n : ℕ) (d : 0 < L) :
    (∑ m ∈ range (2*L), conv (piece n) m) + cascadeSeries 0 * X^shift n =
      part (n+1) L := by
  have e := Finset.sum_congr (s₁:=range (2*L)) rfl (fun i _ ↦ square_terms n i)
  rw [Finset.sum_add_distrib,evens,Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_range.mpr (by omega))] at e
  exact e
end Layers
end
end MandelbrotArea.Faber
