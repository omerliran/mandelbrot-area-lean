module

public import MandelbrotArea.CubicRivals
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
# A lower bound after removing all complete circuits

The exponent of the disk scale equals the exact multiplicity of the
center zero. The polynomial loss occurs only once.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {q' j' k' N M₀ : ℕ} {L C A : ℝ}
open Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

namespace SeparatedAt

variable (l : SeparatedAt c H n R) (s : c ∉ attracting) (p : period H ≤ n)
  (d : dist c (central H).val < R)
include l s p d

public lemma raw (v : x ∈ ball c R) :
    dist x (central H).val^(n/period H) ≤
      (16*R)^(n/period H) * (((n:ℝ)+1)^3 * ‖dyn x n‖) := by
  have a := (center_dist_pos s H).trans d
  have w : dist x (central H).val ≤ 2 * R :=
    (dist_triangle x c _).trans (by linarith only [mem_ball.mp v,d])
  by_cases t : DeepPoint x n
  · obtain ⟨G,z,b,e,_,_⟩ := t.chart
    by_cases i : G = H
    · subst G
      have h : dist x (central H).val ≤ 16*R * ‖z‖ := by
        rcases le_or_gt ‖z‖ (1/2) with u|u
        · rw [← e]
          exact (disk_increment s H u).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left d.le (by norm_num)) (norm_nonneg _))
        linarith only [w,a,mul_lt_mul_of_pos_left u a]
      have f := cubic_interior H b n
      rw [e] at f
      exact (pow_le_pow_left₀ dist_nonneg h _).trans
        ((mul_pow _ _ _).trans_le (mul_le_mul_of_nonneg_left f (by positivity)))
    have h := l.other s p v i b e
    have j : dist x (central H).val ≤ 4 * R := by linarith
    apply (pow_le_pow_left₀ dist_nonneg j _).trans
    rw [show 16*R = 4*R*4 by ring,mul_pow (4*R),mul_assoc]
    exact le_mul_of_one_le_right (by positivity) h
  have h : 1 ≤ 2*(((n:ℝ)+1)^3 * ‖dyn x n‖) := by rw [← mul_assoc]; exact le_of_not_gt t
  have j : dist x (central H).val ≤ 8 * R := by linarith
  have m : 0 < n/period H := Nat.div_pos p (period_pos H)
  have k := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ n/period H from m)
  rw [pow_one] at k
  apply (pow_le_pow_left₀ dist_nonneg j _).trans
  rw [show 16*R = 8*R*2 by ring,mul_pow (8*R),mul_assoc]
  exact le_mul_of_one_le_right (by positivity)
    (h.trans (mul_le_mul_of_nonneg_right k (by positivity)))

public theorem bound {g : ℂ → ℂ} (e : ∀ x, dyn x n = (x-(central H).val)^(n/period H) * g x)
    (q : ‖g (central H)‖ = jac H ^ (n/period H) * ‖dyn (central H) (n%period H)‖)
    (v : x ∈ ball c R) :
    1 ≤ (16*R)^(n/period H) * ((n:ℝ)+1)^3 * ‖g x‖ := by
  have a := (center_dist_pos s H).trans d
  by_cases t : x = (central H).val
  · subst x
    have j := jac_pos H
    have u : 1 ≤ 16*R*jac H := by
      have k : c ∉ ball (central H).val (1/(4*jac H)) :=
        fun m ↦ outside_component s H ((center_estimate H).1 m)
      rw [mem_ball,not_lt,div_le_iff₀ (by positivity)] at k
      linarith only [k,mul_le_mul_of_nonneg_right d.le j.le,mul_pos a j]
    have w := Nat.mod_lt n (period_pos H)
    have z := cubic ((before H (Dirichlet.center_in H)).weaken
      (show n % period H ≤ period H-1 by omega))
    have y : ((n%period H:ℕ):ℝ) + 1 ≤ (n:ℝ)+1 := by
      exact_mod_cast Nat.add_le_add_right (Nat.mod_le _ _) 1
    have h := z.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) y 3)
      (norm_nonneg _))
    rw [q]
    apply (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=n/period H) u) h).trans
    rw [mul_pow]
    exact le_of_eq (by ring)
  have u := l.raw s p d v
  rw [e,norm_mul,norm_pow,← dist_eq_norm] at u
  apply le_of_mul_le_mul_left _ (pow_pos (dist_pos.mpr t) (n/period H))
  linarith only [u]

end SeparatedAt

end
end MandelbrotArea.Periods.Renorm.Visits
