module

public import MandelbrotArea.PushFrequency
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Koebe.DiskArea
import Ray.Misc.Complex
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# A quantitative zero-free region for spectral sums at critical returns
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

variable {τ : ℂ}

public lemma tuned_error (s : Orbit c n X D) (τ : ℂ) (p : X 0 = c) (q : X n = 0) (z : ℂ) :
    poles n X (tune τ D) z + tune τ D n / z - pushed c n X (tune τ D) z =
      signed n (tune τ D) * (z-c)⁻¹ := by
  let U := tune τ D
  have e := (Finset.sum_range_succ (fun i ↦ U i/(z-X i)) n).symm.trans
    (Finset.sum_range_succ' (fun i ↦ U i/(z-X i)) n)
  have y : U 0 = 1 := by simp [U,tune,s.start]
  rw [p,q,sub_zero,y] at e
  change poles n X U z + U n/z - pushed c n X U z = signed n U * _
  rw [pushed,Finset.sum_sub_distrib,← Finset.sum_div,signed,Finset.sum_range_succ',y,poles]
  simp only [div_eq_mul_inv] at *
  linear_combination e

public theorem Orbit.spectral (s : Orbit c n X D) (j : ‖c‖ ≤ 2)
    (p : X 0 = c) (q : X n = 0) (d : ‖τ‖ ≤ 1) :
    ‖tune τ D n‖^2 ≤ 96 * total n D * ‖signed n (tune τ D)‖ := by
  have w : 0 ≤ total n D := (norm_nonneg _).trans (last_le n D)
  rcases eq_or_ne (tune τ D n) 0 with e|e
  · rw [e,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity
  have t := spectral_loss j (s.tuned_transfer τ) d
    (poles_integrable _ _ _ _) (pushed_integrable _ _ _ _) (norm_pos_iff.mpr e)
    ((tuned_bound d D n).trans (last_le n D)) (fun _ v ↦ s.tuned_local d v)
  simp_rw [tuned_error s τ p q,norm_mul,norm_inv] at t
  rw [integral_const_mul] at t
  have m := pole_max c 0 (by norm_num : (0:ℝ) < 4)
  have l := t.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left m (norm_nonneg _)) (by positivity))
  apply le_of_mul_le_mul_left _ Real.pi_pos
  linarith only [l]

public theorem Orbit.no_zero (s : Orbit c n X D) (j : ‖c‖ ≤ 2)
    (p : X 0 = c) (q : X n = 0) (d : ‖τ‖ ≤ 1) :
    signed n (tune τ D) ≠ 0 := by
  rcases eq_or_ne τ 0 with h|h
  · subst τ
    rw [signed,Finset.sum_range_succ']
    simp [tune,s.start]
  intro m
  have v := s.spectral j p q d
  rw [m,norm_zero,mul_zero] at v
  exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (mul_ne_zero (pow_ne_zero _ h)
    (s.regular le_rfl)))).not_ge v

end
end MandelbrotArea.Periods.Pushforward
