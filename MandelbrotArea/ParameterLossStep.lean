module

public import MandelbrotArea.ParameterLossRadius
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
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Bochner.Set

import all MandelbrotArea.Rate

/-!
# Truncated control of the logarithmic radius loss
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace Loss
variable {c x y z w : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}

open Punctures.Contacts
open Finset (range)
variable {a b : ℕ → ℝ}
variable {S : ℕ → Set ℂ} {t u : ℝ}
open Window (size depth)

@[expose] public def level (n : ℕ) (c : ℂ) := -Real.log (cap n c)

public lemma level_nonneg (hc : c ∈ M) (n : ℕ) : 0 ≤ level n c :=
  neg_nonneg.mpr (Real.log_nonpos (positive hc n).le ((cap_small _ _).trans (by norm_num)))

public lemma log_step (hp : 0 ≤ t) (hq : t ≤ 1/2) : -Real.log (1-t) ≤ 2*t := by
  have hx : 0 < 1-t := by linarith
  rw [← Real.log_inv]
  apply (Real.log_le_sub_one_of_pos (inv_pos.mpr hx)).trans
  rw [sub_le_iff_le_add,inv_eq_one_div, div_le_iff₀ hx]
  nlinarith

public theorem step (hc : c ∈ M) (hk : 0 < k)
    (away : c ∉ enlarge (shell (n+1)) (scale k)) :
    level (n+1) c ≤ level n c + 2*(1/2:ℝ)^k := by
  have p := positive hc n
  have e : 0 < 1-(1/2:ℝ)^k := by linarith [half hk]
  have u := Real.log_le_log (mul_pos p e) (shrink hc hk away)
  rw [Real.log_mul p.ne' e.ne'] at u
  unfold level
  linarith [log_step (by positivity) (half hk)]

public theorem accumulate (hc : c ∈ M)
    (away : c ∉ enlarge (shell (n+1)) (scale 1)) (hm : 1 ≤ m) :
    level (n+1) c ≤ level n c + 2*(1/2:ℝ)^m + 2*cost (shell (n+1)) m c := by
  induction m,hm using Nat.le_induction with
  | base => exact (step hc Nat.one_pos away).trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (cost_nonneg _ _ _)))
  | succ m h ih =>
    by_cases hx : c ∈ enlarge (shell (n+1)) (scale (m+1))
    · rw [show cost (shell (n+1)) (m+1) c =
          cost (shell (n+1)) m c + (1/2:ℝ)^(m+1) by
            unfold cost
            rw [Finset.sum_range_succ,toll,indicator_of_mem hx],pow_succ]
      linarith
    exact (step hc (Nat.succ_pos _) hx).trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (cost_nonneg _ _ _)))
end Loss
end
end MandelbrotArea.Periods
