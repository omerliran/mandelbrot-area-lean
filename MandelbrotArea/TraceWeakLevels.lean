module

public import MandelbrotArea.TraceWeakTubes
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

import Ray.Misc.Complex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial

public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Ray.Multibrot.Potential
import Ray.Multibrot.Basic
import Ray.Dynamics.Potential
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A geometric estimate for the cost of truncating the logarithm
-/

open Set Filter Metric MeasureTheory
open scoped ENNReal
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube
namespace Weak
open scoped Classical
variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {ν : Measure (ℂ × ℂ)}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {μ : Space}

public lemma positive (h : ℕ) : 0 < radius h := pow_pos (scale_pos _) _

public lemma unit (h : ℕ) : radius h ≤ 1 :=
  pow_le_one₀ (scale_pos _).le (scale_le _)

public lemma smaller (u : i ≤ j) : radius j ≤ radius i := by
  refine pow_le_pow_left₀ (scale_pos j).le ?_ _
  exact (inv_le_inv₀ (by positivity : (0:ℝ) < 2^j) (by positivity : (0:ℝ) < 2^i)).mpr
    (pow_le_pow_right₀ (by norm_num) u)

public lemma shrinking : Tendsto radius atTop (𝓝 0) := by
  have A := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).pow 8192
  change Tendsto (fun h : ℕ ↦ radius h) atTop (𝓝 0)
  simpa only [one_div,inv_pow,zero_pow (by decide : 8192 ≠ 0),radius,scale] using A

public lemma log_cost (h : ℕ) : -Real.log (radius (h+1)) ≤ 8192*(2:ℝ)^h := by
  have b : ((h+1:ℕ):ℝ) ≤ 2^h := by exact_mod_cast (show h+1 ≤ 2^h from Nat.lt_two_pow_self)
  have e := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  rw [radius,scale,Real.log_pow,Real.log_inv,Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [b,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) (h+1))]

/-- The cost of replacing a logarithm by its truncation is charged
to one shrinking tube. -/
public lemma charge_level (v : 0 ≤ t) (l : t < radius h) :
    ∃ j ≥ h, t < radius j ∧
      |Real.log t - Real.log (max (radius h) t)| ≤ 8192*(2:ℝ)^j := by
  classical
  rw [max_eq_left l.le]
  have w := Real.log_nonpos (positive h).le (unit h)
  rcases v.eq_or_lt with rfl|p
  · refine ⟨h,le_rfl,l,?_⟩
    have g := Real.log_le_log (positive _) (smaller (Nat.le_succ h))
    rw [Real.log_zero,zero_sub,abs_neg,abs_of_nonpos w]
    exact (neg_le_neg g).trans (log_cost h)
  have E : ∃ j, radius j ≤ t := (shrinking.eventually (ge_mem_nhds p)).exists
  have b : h < Nat.find E := by
    by_contra! y
    exact l.not_ge ((smaller y).trans (Nat.find_spec E))
  let j := Nat.find E - 1
  have a : j+1 = Nat.find E := by unfold j;omega
  refine ⟨j,by omega,lt_of_not_ge (Nat.find_min E (by omega : j < Nat.find E)),?_⟩
  have y := Real.log_le_log (positive _) (show radius (j+1) ≤ t by rw [a];exact Nat.find_spec E)
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log p l.le))]
  linarith only [w,y,log_cost j]
end Weak
end Tube

end
end MandelbrotArea.Periods.Backward
