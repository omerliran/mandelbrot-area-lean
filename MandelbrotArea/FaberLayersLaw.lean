module

public import MandelbrotArea.FaberBlockResidual
public import MandelbrotArea.TreeInverseTaylor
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
# A universal recursion for the inverse dynamical coordinate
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

/-- The same recursion works for a fixed parameter, for the exterior
parameter series, or in a polynomial ring. Here h stands for one half. -/
@[expose] public def level (h a x : 𝕜) : ℕ → 𝕜
  | 0 => 1
  | m+1 => h * ((if 2 ∣ m+1 then x^((m+1)/2)*level h a x ((m+1)/2) else 0) -
      (if m = 0 then a else 0) -
      ∑ i : Fin m, level h a x (i.val+1)*level h a x (m-i.val))
termination_by n => n
decreasing_by all_goals omega

public lemma step (h a x : 𝕜) (m : ℕ) :
    level h a x (m+1) =
    h*((if 2 ∣ m+1 then x^((m+1)/2)*level h a x ((m+1)/2) else 0) -
      (if m = 0 then a else 0) -
      ∑ i ∈ range m, level h a x (i+1)*level h a x (m-i)) := by
  rw [level,Fin.sum_univ_eq_sum_range (fun i ↦ level h a x (i+1)*level h a x (m-i))]

public lemma level_map (f : 𝕜 →+* 𝕝) (h a x : 𝕜) (m : ℕ) :
    f (level h a x m) = level (f h) (f a) (f x) m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => rw [level,level,map_one]
    | succ m =>
      rw [step,step,map_mul,map_sub,map_sub,map_sum,apply_ite f,apply_ite f,
        map_mul,map_pow,map_zero,ih _ (by omega)]
      congr 2
      apply Finset.sum_congr rfl
      intro i l
      have b := Finset.mem_range.mp l
      rw [map_mul,ih _ (by omega),ih _ (by omega)]

public lemma level_one (h a x : 𝕜) : level h a x 1 = -(h*a) := by
  rw [step]
  simp
end Layers
end
end MandelbrotArea.Faber
