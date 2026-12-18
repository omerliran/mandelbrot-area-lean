module

public import MandelbrotArea.CubicRecord
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Passing from a derivative record to a center of any earlier period

After removing all complete circuits at the center, compare the
remaining analytic factor at the two parameters. The incomplete
circuit uses a reverse comparison.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {p q' j' k' N M₀ : ℕ} {L C A : ℝ}
open Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

public lemma factor_allowance (a : 1 ≤ C) (p : 0 < k) (v : 0 < r)
    (l : r ≤ scaleFactor C n * R)
    (t : R^k * B ≤ C) :
    (16*r*((n:ℝ)+1)^3)^k * B ≤ (scaleFactor C n * spread C n)^k := by
  have b := one_pos.trans_le a
  have w := one_pos.trans (scale_pos a n)
  have y : 16*r*((n:ℝ)+1)^3 ≤ (scaleFactor C n * (16*((n:ℝ)+1)^3))*R := by
    linarith only [mul_le_mul_of_nonneg_right l (show 0 ≤ ((n:ℝ)+1)^3 by positivity)]
  by_cases e : B ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) e).trans
      (pow_nonneg (mul_nonneg w.le (one_pos.trans (spread_one a n)).le) k)
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) y k) (le_of_not_ge e)).trans
  rw [mul_pow _ R,mul_assoc,spread,← mul_assoc _ _ C,mul_pow _ C]
  have h := pow_le_pow_right₀ a (show 1 ≤ k from p)
  rw [pow_one] at h
  exact mul_le_mul_of_nonneg_left (t.trans h) (by positivity)

public theorem Room.upper (h : Room c C n H) (a : 1 ≤ C) (s : c ∉ attracting)
    (v : ‖dyn c n‖ ≤ C) :
    (dist c (central H).val * jac H)^(n/period H) * ‖dyn (central H) (n%period H)‖ ≤
      Real.exp 1^(n/period H) * ‖dyn c n‖ := by
  let d := dist c (central H).val
  let R := scaleFactor C n * d
  have p := period_pos H
  have j := Nat.div_pos h.1 p
  have b : 0 < d := center_dist_pos s H
  have r : d < R := Room.inside a s H n
  have w := b.trans r
  obtain ⟨g,u,e,q⟩ := remove_cycles H n
  have z : d^(n/period H) * ‖g c‖ = ‖dyn c n‖ := by
    rw [e,norm_mul,norm_pow,← dist_eq_norm]
  have y : 1 < scaleFactor C n * spread C n :=
    one_lt_mul_of_lt_of_le (scale_pos a _) (spread_one a _).le
  have m := root_comparison (f:=g) (c:=c) (z:=(central H).val) w
    (show 0 < 16*R*((n:ℝ)+1)^3 by positivity) y j (fun x _ ↦ u x) (by
      intro x hx
      refine (h.2.bound s h.1 r e q hx).trans ?_
      rw [mul_pow (16*R)]
      have t := pow_le_pow_right₀ (one_le_pow₀ (by simp) :
        1 ≤ ((n:ℝ)+1)^3) (show 1 ≤ n/period H from j)
      rw [pow_one] at t
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t (by positivity))
        (norm_nonneg _)) (factor_allowance (R:=d) a j w le_rfl (z.trans_le v))
      (by rw [mem_ball,dist_comm]; exact r) (by
        change 2 * Real.log (factor (spread C n)*spread C n) * d ≤ factor (spread C n)*d-d
        linarith only [mul_le_mul_of_nonneg_right (factor_log (spread_one a n).le) b.le])
  rw [mul_pow,mul_assoc,← q,← z,mul_left_comm (Real.exp 1 ^ _)]
  exact mul_le_mul_of_nonneg_left m (by positivity)

public theorem Room.comparison (h : Room c C n H) (a : 1 ≤ C) (s : c ∉ attracting)
    (v : Low c C n) :
    dist c (central H).val * jac H ≤ C * Real.exp 1 ^ 2 := by
  have p := period_pos H
  have j := Nat.div_pos h.1 p
  have t := Nat.mod_lt n p
  have w := norm_pos_iff.mpr ((before H (Dirichlet.center_in H)).weaken
    (show n % period H ≤ period H-1 by omega)).nonzero
  have e := Real.exp_pos 1
  have b := one_pos.trans_le a
  apply le_of_pow_le_pow_left₀ j.ne' (by positivity)
  apply le_of_mul_le_mul_right _ w
  refine (h.upper a s v.bounded).trans ?_
  refine (mul_le_mul_of_nonneg_left (h.lower a s v t) (by positivity :
    0 ≤ Real.exp 1 ^ (n/period H))).trans ?_
  have y := pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le a
    (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1))) (show 1 ≤ n/period H from j)
  rw [pow_one] at y
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left y (by positivity)).trans_eq
    (by rw [← mul_pow]; ring_nf)

end
end MandelbrotArea.Periods.Renorm.Visits
