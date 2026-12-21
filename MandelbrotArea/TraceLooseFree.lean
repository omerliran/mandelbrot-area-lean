module

public import MandelbrotArea.TraceTubeMeasure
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

/-!
# Finite orbit segments without trapping disks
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
namespace Loose
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

/-- The orbit never meets a round disk carried strictly inside
itself by a positive iterate. -/
@[expose] public def Free (c z : ℂ) : Prop :=
  ∀ (i q : ℕ), 0 < q → ∀ (w : ℂ) (R r : ℝ), r < R →
    (quad c)^[i] z ∈ ball w R →
    ¬ MapsTo ((quad c)^[q]) (ball w R) (closedBall w r)

public lemma Free.shift (s : Free c z) (m : ℕ) : Free c ((quad c)^[m] z) := by
  intro i q a w R r b v
  rw [← iterate_add_apply] at v
  exact s _ _ a w R r b v

public lemma Free.here (s : Free c z) (a : 0 < q) (v : z ∈ ball w R)
    (b : r < R) : ¬ MapsTo ((quad c)^[q]) (ball w R) (closedBall w r) :=
  s 0 q a w R r b v

public lemma chain (c z : ℂ) (m i : ℕ) :
    ‖mulAt c z (m+i)‖ = ‖mulAt c ((quad c)^[m] z) i‖ * ‖mulAt c z m‖ := by
  rw [(Tube.split c z m i).1,norm_mul]

public lemma step (c z : ℂ) (i : ℕ) :
    ‖mulAt c z (i+1)‖ = 2 * ‖(quad c)^[i] z‖ * ‖mulAt c z i‖ := by
  rw [mulAt_step,norm_mul,norm_mul,Complex.norm_two,point]

public lemma nonzero (v : 0 < δ) (b : Clear c z n δ) : 0 < ‖mulAt c z n‖ := by
  induction n with
  | zero => simp [mulAt,orbit]
  | succ n ih =>
    rw [step]
    exact mul_pos (mul_pos (by norm_num) (v.trans_le (b n (Nat.lt_succ_self _))))
      (ih fun j l ↦ b j (by omega))

public lemma quadratic (c x z : ℂ) :
    dist (quad c x) (quad c z) ≤ 2 * ‖z‖ * dist x z + dist x z ^ 2 := by
  simp only [dist_eq_norm,quad]
  rw [show x^2+c-(z^2+c) = 2*z*(x-z)+(x-z)^2 by ring]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_mul,norm_mul,Complex.norm_two,norm_pow]
end Loose
end Tube

end
end MandelbrotArea.Periods.Backward
