module

public import MandelbrotArea.FaberLayersLaw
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
# The square identity and homogeneity of the universal coefficients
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

@[expose] public def conv (F : ℕ → 𝕜) (m : ℕ) :=
  ∑ i ∈ range (m+1), F i * F (m-i)

public lemma ends (F : ℕ → 𝕜) (u : F 0 = 1) (m : ℕ) :
    conv F (m+1) = 2 * F (m+1) + ∑ i ∈ range m, F (i+1)*F (m-i) := by
  rw [conv,Finset.sum_range_succ,Finset.sum_range_succ']
  simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,Nat.sub_self,u,mul_one,one_mul]
  ring

public theorem square (h a x : 𝕜) (p : 2*h=1) (m : ℕ) :
    conv (level h a x) m + (if m=1 then a else 0) =
      if 2 ∣ m then x^(m/2)*level h a x (m/2) else 0 := by
  cases m with
  | zero => simp [conv,level.eq_1]
  | succ m =>
    rw [ends _ (level.eq_1 ..),step,← mul_assoc,p,one_mul]
    simp only [Nat.succ.injEq,sub_add_cancel]

public theorem homogeneous (h a x t : 𝕜) (m : ℕ) :
    level h (a*t) (x*t) m = t^m * level h a x m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => rw [level,level,pow_zero,one_mul]
    | succ m =>
      have w :
          (∑ i ∈ range m, level h (a*t) (x*t) (i+1) * level h (a*t) (x*t) (m-i)) =
          t^(m+1) * ∑ i ∈ range m, level h a x (i+1)*level h a x (m-i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i l
        have b := Finset.mem_range.mp l
        rw [ih (i+1) (by omega),ih (m-i) (by omega),mul_mul_mul_comm,← pow_add,
          show i+1+(m-i) = m+1 by omega]
      have K : (if m = 0 then a*t else 0) = t^(m+1)*(if m = 0 then a else 0) := by
        split
        · next e => rw [e];ring
        ring
      rw [step,step,w,K]
      split
      · next f =>
        rw [ih _ (by omega),mul_pow]
        have e : t^(m+1) = t^((m+1)/2)*t^((m+1)/2) := by
          rw [← pow_add,show (m+1)/2 + (m+1)/2 = m+1 by omega]
        rw [e]
        ring
      ring
end Layers
end
end MandelbrotArea.Faber
