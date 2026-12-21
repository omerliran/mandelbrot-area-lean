module

public import MandelbrotArea.FaberLayersApproximation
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
# Separation of the layers on successive blocks of each row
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

/-- Block index m starts at zero, corresponding to the first odd
power 2m+1 in the exterior Laurent series. -/
@[expose] public def value (m j : ℕ) := cf j (layer (m+1))
@[expose] public def place (n m j : ℕ) := 2^n-1 + m*shift n + j

public lemma offset (n m j : ℕ) :
    2^n + place n m j = (m+1)*shift n+j := by
  have e := shift_eq n
  have b := Nat.one_le_two_pow (n:=n)
  rw [place,Nat.succ_mul]
  omega

public theorem separate (q : j < shift n) (m : ℕ) :
    MandelbrotArea.coeff (rest n) (place n m j) =
      (∑ i ∈ range m, value i ((m-i)*shift n+j)) + value m j := by
  rw [rest_coeff,offset,recover (L:=m+2) (by rw [Nat.succ_mul (m+1)];omega),
    Finset.sum_range_succ,Finset.sum_range_succ',piece_zero,coeff_one,
    ite_eq_right (Nat.ne_of_gt (Nat.add_pos_left (Nat.mul_pos (Nat.succ_pos _) (shift_pos n)) _)),
    add_zero,piece,coeff_mul_X_pow',ite_eq_left (Nat.le_add_right ..),Nat.add_sub_cancel_left]
  congr 1
  apply Finset.sum_congr rfl
  intro i l
  have b := (Finset.mem_range.mp l).le
  have e : (m+1)*shift n+j = ((m-i)*shift n+j) + (i+1)*shift n := by
    rw [Nat.add_right_comm,← Nat.add_mul,show m-i+(i+1)=m+1 by omega]
  rw [piece,e,coeff_mul_X_pow]
  rfl

public lemma shift_top : Tendsto shift atTop atTop :=
  tendsto_atTop_mono (fun n ↦ Nat.sub_le (shift n) 1) width_top

public lemma place_inj {i j p q : ℕ} (r : j < shift n) (s : q < shift n)
    (e : place n i j = place n p q) : i = p ∧ j = q := by
  have d := congrArg (fun k ↦ 2^n + k) e
  change 2^n + place n i j = 2^n + place n p q at d
  rw [offset,offset] at d
  have b : i=p := by
    rcases lt_trichotomy i p with y|y|y
    · have w := Nat.mul_le_mul_right (shift n) (Nat.succ_le_succ y)
      change (i+1+1)*shift n ≤ (p+1)*shift n at w
      rw [Nat.succ_mul (i+1)] at w
      omega
    · exact y
    have w := Nat.mul_le_mul_right (shift n) (Nat.succ_le_succ y)
    change (p+1+1)*shift n ≤ (i+1)*shift n at w
    rw [Nat.succ_mul (p+1)] at w
    omega
  subst i
  exact ⟨rfl,Nat.add_left_cancel d⟩
end Layers
end
end MandelbrotArea.Faber
