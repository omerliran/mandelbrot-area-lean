module

public import MandelbrotArea.TraceFiberSlack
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

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Separation of preimages by the reciprocal terminal derivative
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
namespace Fiber
open Loose Wide
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ} {P : ℕ → Set ℂ} {X Y : ℂ → ℝ≥0∞} {B : ℝ≥0∞}

/-- A disk controlled using the expansion of one orbit only. -/
public structure Shield (c z : ℂ) (n : ℕ) (b r : ℝ) : Prop where
  pos : 0 < b
  radius : 0 < r
  clear : Clear c z n b
  cost : ∀ i ≤ n, 9*((n:ℝ)+1)^2*(r*‖mulAt c z i‖) ≤ b

public lemma Shield.propagate (H : Shield c z n b r) (d : dist x z < 2*r) (l : i ≤ n) :
    dist ((quad c)^[i] x) ((quad c)^[i] z) ≤ factor n i * r * ‖mulAt c z i‖ := by
  induction i with
  | zero =>
    simpa [mulAt,orbit] using d.le.trans
      (mul_le_mul_of_nonneg_right (factor_ge n 0) H.radius.le)
  | succ i ih =>
    rw [iterate_succ_apply',iterate_succ_apply',Loose.step]
    exact (Loose.quadratic ..).trans (absorb (by omega) H.radius.le (norm_nonneg _)
      dist_nonneg (norm_nonneg _) (H.cost i (by omega)) (H.clear i l) (ih (by omega)))

public lemma Shield.size (H : Shield c z n b r) : 2*r ≤ b := by
  refine (mul_le_mul_of_nonneg_right (factor_ge n 0) H.radius.le).trans ?_
  simpa [mulAt,orbit] using local_bound (Nat.zero_le n) H.radius.le (norm_nonneg _)
    (H.cost 0 (Nat.zero_le n))

/-- At the first merge the two preimages must be opposite, which
contradicts forward control at the preceding time. -/
public theorem Shield.separation (H : Shield c z n b r) (g : x ≠ z)
    (e : (quad c)^[n] x = (quad c)^[n] z) : 2*r ≤ dist x z := by
  by_contra! d
  suffices F : ∀ i ≤ n, (quad c)^[i] x ≠ (quad c)^[i] z from F n le_rfl e
  intro i l
  induction i with
  | zero => exact g
  | succ i ih =>
    intro p
    rw [iterate_succ_apply',iterate_succ_apply',quad,quad,add_left_inj] at p
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp p with y|y
    · exact ih (by omega) y
    have k : i ≤ n := by omega
    have q := (H.propagate d k).trans
      (local_bound k H.radius.le (norm_nonneg _) (H.cost i k))
    rw [dist_eq_norm,y,sub_eq_add_neg,← neg_add,norm_neg,← two_mul,norm_mul,Complex.norm_two] at q
    linarith only [H.pos,H.clear i l,q]
end Fiber
end Tube

end
end MandelbrotArea.Periods.Backward
