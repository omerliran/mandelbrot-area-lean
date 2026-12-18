module

public import MandelbrotArea.RepeatSpacing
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
# Coverage from individual spacings of finite critical orbits

The multiple can be chosen separately at each level. If the coverage
inequality fails, both alternatives together must come arbitrarily
close to every sufficiently high center relative to its distance from
the parameter, for every choice of the multiple.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnRatio
noncomputable section

open ReturnJet
variable {a c z : ℂ} {n k : ℕ} {r : ℝ}

variable {K : ℝ} {b : ↑centers}

@[expose] public def Free (c : ℂ) (b : ↑centers) (k : ℕ) (K : ℝ) : Prop :=
  ∀ z, Target (index b) k z → dist c b.val ^ 2 ≤ K * dist z b.val ^ 2

public theorem free_iff (p : 0 ≤ K) : Free c b k K ↔ dist c b.val ^ 2 ≤ K * radius b k ^ 2 := by
  obtain ⟨z,h,e⟩ := closest b k
  refine ⟨fun u ↦ by rw [e]; exact u z h,fun u x hx ↦ u.trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (radius_pos b k).le (radius_le b hx) _) p

public lemma score_eq (c : ℂ) (b : ↑centers) :
    score c (componentOf b) = (dist c b.val * unitScale b)^2 := by
  rw [score,jac,show central (componentOf b) = b from center_bijection.injective (central_spec _)]
  rfl

public theorem Free.bound (u : Free c b k K) (p : 0 ≤ K) :
    score c (componentOf b) ≤ 25344^2 * K := by
  rw [score_eq,mul_pow]
  refine (mul_le_mul_of_nonneg_right ((free_iff p).mp u) (sq_nonneg _)).trans ?_
  rw [mul_assoc,← mul_pow,mul_comm _ K]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg (radius_pos b k).le (scale_pos b).le) (bounds b k).2 _) p

public theorem free_of_score (u : score c (componentOf b) ≤ K) (k : ℕ) :
    Free c b k (16*K) := by
  rw [score_eq] at u
  have p : 0 ≤ K := (sq_nonneg _).trans u
  rw [free_iff (by positivity)]
  apply le_of_mul_le_mul_right _ (pow_pos (scale_pos b) 2)
  rw [← mul_pow,mul_assoc _ (radius b k^2),← mul_pow]
  have t := pow_le_pow_left₀ (by norm_num) (bounds b k).1 2
  linarith [mul_le_mul_of_nonneg_left t p]

public theorem coverage {B : ℕ → ↑centers} (i : Injective B) (p : 0 < K)
    (t : ∀ j : ℕ, ∃ k, Free c (B j) k (K*((j:ℝ)+1))) : Ample c := by
  refine ample_of_scores (fun j ↦ componentOf (B j)) (center_bijection.injective.comp i)
    (K := 25344^2*K) (by positivity) fun j ↦ ?_
  rw [mul_assoc]
  exact (t j).choose_spec.bound (by positivity)

public theorem frequent (p : 0 < K) (t : ∃ᶠ n in atTop, ∃ b : ↑centers,
    index b = n ∧ ∃ k, Free c b k K) : Ample c := by
  obtain ⟨q,m,h⟩ := Nat.exists_strictMono_subsequence (frequently_atTop'.mp t)
  choose B l d using h
  refine coverage (B:=B) (fun i j e ↦ m.injective
    ((l i).symm.trans ((congrArg index e).trans (l j)))) p fun j ↦ ?_
  obtain ⟨k,u⟩ := d j
  exact ⟨k,fun z hz ↦ (u z hz).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right p.le (by simp)) (sq_nonneg _))⟩

public theorem obstruction (h : ¬ Ample c) (p : 0 < r) :
    ∀ᶠ n in atTop, ∀ b : ↑centers, index b = n → ∀ k : ℕ,
      ∃ z, Target n k z ∧ dist z b.val < r * dist c b.val := by
  have z : ∀ᶠ n in atTop, ¬ ∃ b : ↑centers, index b = n ∧ ∃ k, Free c b k (1/r^2) :=
    not_frequently.mp fun t ↦ h (frequent (by positivity) t)
  filter_upwards [z] with n y b e k
  subst n
  by_contra! u
  refine y ⟨b,rfl,k,fun x hx ↦ ?_⟩
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_comm,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (u x hx) _

end
end MandelbrotArea.Periods.ReturnRatio
