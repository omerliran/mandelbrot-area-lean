module

public import MandelbrotArea.ReturnGradient
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Quantitative linearization at every center

The normalized return has no fold in a disk whose radius is
one thirty-second of the conformal radius. The local inverse
estimate applies uniformly to pairs of points.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section


open Renorm
variable {c p z w : ℂ} {n q : ℕ} {g f : ℂ → ℂ} {U V : Set ℂ}

variable {a : ↑centers}

@[expose] public def core (a : ↑centers) := closedBall a.val (1/(32*unitScale a))

public lemma core_iff : c ∈ core a ↔ dist c a.val * unitScale a ≤ 1/32 := by
  have v := scale_pos a
  rw [core,mem_closedBall,le_div_iff₀ (by positivity)]
  constructor <;> intro t <;> linarith

public lemma derivative_lower (h : c ∈ core a) :
    unitScale a / 2 ≤ ‖deriv (J (index a)) c‖ := by
  have k := gradient (core_iff.mp h)
  have u := norm_sub_norm_le (centerDerivative a.val (index a)) (deriv (J (index a)) c)
  rw [norm_sub_rev,← unitScale] at u
  linarith

public theorem curvature (h : c ∈ core a) :
    ‖deriv (deriv (J (index a))) c‖ ≤ 108 * ‖deriv (J (index a)) c‖^2 := by
  have p := scale_pos a
  have j := core_iff.mp h
  have e := pow_le_pow_left₀ (by positivity) (derivative_lower h) 2
  exact (second_point j).trans (by
    linarith [mul_le_mul_of_nonneg_left j (sq_nonneg (unitScale a))])

public lemma linear_error (hz : z ∈ core a) (hw : w ∈ core a) :
    ‖J (index a) w - J (index a) z - centerDerivative a.val (index a) * (w-z)‖ ≤
      unitScale a / 2 * ‖w-z‖ := by
  let A := centerDerivative a.val (index a)
  let g := fun t ↦ J (index a) t - A*t
  have d (x : ℂ) : HasDerivAt g (deriv (J (index a)) x - A) x := by
    simpa only [mul_one] using! ((analytic (index a) x).differentiableAt.hasDerivAt.fun_sub
      ((hasDerivAt_id' x).const_mul A))
  have t := (convex_closedBall _ _).norm_image_sub_le_of_norm_deriv_le (f := g)
    (C := unitScale a / 2) (fun x _ ↦ (d x).differentiableAt)
    (fun x hx ↦ by rw [(d x).deriv]; exact gradient (core_iff.mp hx)) hz hw
  convert t using 2
  unfold g A
  ring

public theorem separation_core (hz : z ∈ core a) (hw : w ∈ core a) :
    unitScale a / 2 * ‖w-z‖ ≤ ‖J (index a) w - J (index a) z‖ := by
  have b := linear_error hz hw
  have l := norm_sub_norm_le (centerDerivative a.val (index a)*(w-z)) (J (index a) w - J (index a) z)
  rw [norm_sub_rev (centerDerivative _ _ * _),norm_mul,← unitScale] at l
  linarith

public theorem univalent_core (a : ↑centers) : InjOn (J (index a)) (core a) := by
  intro x hx y hy e
  have d := separation_core hy hx
  rw [e,sub_self,norm_zero] at d
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (nonpos_of_mul_nonpos_right d (half_pos (scale_pos a))) (norm_nonneg _)))

end
end MandelbrotArea.Periods.ReturnJet
