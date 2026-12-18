module

public import MandelbrotArea.ContactEscape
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
# Coverage using only polynomial computations at the given parameter

The radius and the tested period are free choices. No separation,
choice of inverse branch, or convergence of radii is assumed.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

namespace LocalSize
open scoped ComplexConjugate
variable {a b : ℂ} {δ : ℝ}


public lemma no_zero (s : c ∉ attracting) (n : ℕ) : critical n c ≠ 0 := by
  intro e
  obtain ⟨H,h,_⟩ := hit e
  exact (center_dist_pos s H).ne' (by rw [h,dist_self])

public theorem local_coverage (s : c ∉ attracting) (b : 1 ≤ B) (l : 0 < L)
    (w : ∃ᶠ n in atTop, ∃ (R : ℝ) (a : ℂ), 0 < R ∧ a ∈ ball c R ∧ critical n a = 0 ∧
      dist c a * R ≤ L * (R^2 - dist c a ^ 2) ∧ ∀ z ∈ sphere c R, ‖dyn z (n+1)‖ ≤ B) :
    Ample c := by
  have y := one_pos.trans_le b
  apply infinite_scores (show 0 < (L*B)^2 by positivity)
  intro t
  have h := (t.eventually_all (p:=fun H n ↦ ∀ R : ℝ, dist c (central H).val ≤ R →
    ¬∀ z ∈ sphere c R, ‖dyn z n‖ ≤ B^n)).mpr (fun H _ ↦ too_far s H b)
  obtain ⟨n,⟨R,a,p,v,e,q,u⟩,j⟩ := (w.and_eventually
    ((tendsto_add_atTop_nat 1).eventually h)).exists
  obtain ⟨H,rfl,_,d⟩ := contact p b l u v e q
  have k := pow_le_pow_right₀ b (show 1 ≤ n+1 from Nat.succ_pos _)
  rw [pow_one] at k
  have m : dist c (central H).val ≤ R := by rw [dist_comm]; exact (mem_ball.mp v).le
  exact j H (pow_le_pow_left₀ (mul_nonneg dist_nonneg (jac_pos _).le) d 2) R m
    (fun z u₀ ↦ (u z u₀).trans k)

public theorem check_coverage (s : c ∉ attracting) (b : 1 ≤ B)
    (w : ∃ᶠ n in atTop, ∃ r, 0 < r ∧ passes c n r ∧ price c (n+1) (2*r) ≤ B) :
    Ample c := by
  refine local_coverage s b (by norm_num : (0:ℝ) < 2/3) (w.mono ?_)
  rintro n ⟨r,p,h,t⟩
  obtain ⟨a,v,e⟩ := ((passes_iff (no_zero s n) r).mp h).sound (no_zero s n) p
  have y := mem_ball.mp v
  rw [dist_comm] at y
  refine ⟨2*r,a,by positivity,mem_ball.mpr (by rw [dist_comm]; linarith),e,?_,
    fun _ j ↦ (price_bound j _).trans t⟩
  linarith only [pow_le_pow_left₀ dist_nonneg y.le 2,mul_le_mul_of_nonneg_right y.le p.le]

public theorem failure (s : c ∉ attracting) (v : ¬Ample c) (b : 1 ≤ B) :
    ∀ᶠ n in atTop, ∀ r, 0 < r → passes c n r → B < price c (n+1) (2*r) := by
  by_contra! w
  exact v (check_coverage s b w)

end LocalSize

end
end MandelbrotArea.Periods.Renorm.Visits
