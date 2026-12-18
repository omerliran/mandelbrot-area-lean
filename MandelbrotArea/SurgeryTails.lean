module

public import MandelbrotArea.SurgeryFractional
public import MandelbrotArea.ContactEscape
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Complete dynamical derivative tails at arbitrary record times
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

open Renorm.Visits

/-- A product of k consecutive orbit derivatives starting at P_j. -/
@[expose] public def product (c : ℂ) (j : ℕ) : ℕ → ℂ
  | 0 => 1
  | k+1 => 2*critical (j+k) c * product c j k

public lemma product_analytic (x : ℂ) (j k : ℕ) :
    AnalyticAt ℂ (fun t ↦ product t j k) x := by
  induction k with
  | zero => exact analyticAt_const
  | succ k ih =>
    exact (analyticAt_const.mul ((critical_entire _).analyticAt _)).mul ih

public lemma product_eq (x : ℂ) (j k : ℕ) :
    dyn x (j+k) = dyn x j * product x j k := by
  induction k with
  | zero => simp [product]
  | succ k ih =>
    rw [← Nat.add_assoc,dyn_succ,ih,product]
    ring

/-- The unnormalized tail from time j to time n. It has no poles. -/
@[expose] public def tail (n j : ℕ) (x : ℂ) := product x j (n-j)

public lemma tail_analytic (n j : ℕ) (x : ℂ) : AnalyticAt ℂ (tail n j) x :=
  product_analytic x _ _

public lemma tail_eq (u : j ≤ n) (x : ℂ) :
    dyn x n = dyn x j * tail n j x := by
  simpa only [Nat.add_sub_of_le u,tail] using product_eq x j (n-j)

public lemma tail_zero (n : ℕ) (x : ℂ) : tail n 0 x = dyn x n := by
  simpa only [show dyn x 0 = 1 from rfl,one_mul] using (tail_eq (Nat.zero_le n) x).symm

@[expose] public def tailRegion (n : ℕ) (B : ℝ) :=
  {x : ℂ | ∀ j ≤ n, ‖tail n j x‖ ≤ B}

public lemma low_tailRegion (e : InfiniteReturns c) (u : Low c B n) : c ∈ tailRegion n B := by
  intro j m
  have a := u j m
  rw [tail_eq m c,norm_mul,mul_comm] at a
  exact le_of_mul_le_mul_right a (norm_pos_iff.mpr (e.nonzero _))

public theorem frequent_tailRegion : ∃ B, 1 ≤ B ∧ ∀ c, InfiniteReturns c →
    ∃ᶠ n : ℕ in atTop, c ∈ tailRegion n B := by
  obtain ⟨B,a,b⟩ := frequent_low
  exact ⟨B,a,fun c h ↦ (b c h).mono fun _ u ↦ low_tailRegion h u⟩

/-- At a center of period p the tail starting at n mod p contains
exactly the complete cycles. Its leading coefficient has absolute value
J^(n/p), with no residual derivative on the right. -/
public theorem tail_factor (V : ↑components) (n : ℕ) :
    ∃ g : ℂ → ℂ, (∀ x, AnalyticAt ℂ g x) ∧
      (∀ x, tail n (n%period V) x = (x-(central V).val)^(n/period V) * g x) ∧
      ‖g (central V)‖ = jac V ^ (n/period V) := by
  let j := n%period V
  let k := n/period V
  let a := (central V).val
  have s : j < period V := Nat.mod_lt n (period_pos V)
  have d : dyn a j ≠ 0 := ((before V (Dirichlet.center_in V)).weaken
    (show j ≤ period V-1 by omega)).nonzero
  obtain ⟨g,u,b,m⟩ := remove_cycles V n
  let q := fun x ↦ tail n j x / (x-a)^k
  let w := update q a (g a / dyn a j)
  have t (x : ℂ) : tail n j x = (x-a)^k * w x := by
    by_cases e : x = a
    · have h : dyn a j * tail n j a = (a-a)^k * g a :=
        (tail_eq (Nat.mod_le n (period V)) a).symm.trans (b _)
      subst x
      rw [show w a = _ from update_self _ _ _]
      apply mul_left_cancel₀ d
      rw [h]
      field_simp
    rw [show w x = q x from update_of_ne e _ _]
    exact (mul_div_cancel₀ _ (pow_ne_zero k (sub_ne_zero.mpr e))).symm
  refine ⟨w,?_,t,?_⟩
  · intro x
    by_cases e : x = a
    · subst x
      refine ((u a).div (dyn_analytic _ _) d).congr ?_
      filter_upwards [(dyn_analytic a j).continuousAt.eventually_ne d] with z y
      change g z / dyn z j = w z
      by_cases v : z = a
      · subst z; exact (update_self a (g a/dyn a j) q).symm
      have l : dyn z j * tail n j z = (z-a)^k * g z :=
        (tail_eq (Nat.mod_le n (period V)) z).symm.trans (b _)
      rw [t,mul_left_comm] at l
      exact (div_eq_iff y).mpr
        (by rw [mul_comm]; exact (mul_left_cancel₀ (pow_ne_zero k (sub_ne_zero.mpr v)) l).symm)
    have y : AnalyticAt ℂ q x := (tail_analytic n j x).div
      ((analyticAt_id.sub analyticAt_const).fun_pow k) (pow_ne_zero _ (sub_ne_zero.mpr e))
    refine y.congr ?_
    filter_upwards [eventually_ne_nhds e] with z v
    exact (update_of_ne v (g a/dyn a j) q).symm
  change ‖w a‖ = _
  rw [show w a = _ from update_self _ _ _,norm_div,show ‖g a‖ = _ from m]
  exact mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr d)

end
end MandelbrotArea.Periods.Surgery
