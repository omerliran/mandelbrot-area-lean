module

public import MandelbrotArea.ClusterCutoff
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
# A bound on the multiplier derivative from neighboring multiplicity

No separation hypothesis is imposed here. The bound counts all
centers in the finite search, with their exact multiplicities.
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

namespace Cluster

variable {G : ↑components} {I W : Finset (↑components)}


open scoped Classical

public lemma influence_le (o : Outer c (dist c (central H).val) I) (s : c ∉ attracting)
    (n : ℕ) : influence c n H (I.erase H) ≤ 2^mass n I := by
  have v : mass n (I.erase H) ≤ mass n I :=
    Finset.sum_le_sum_of_subset (Finset.erase_subset H I)
  apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) v)
  rw [mass,← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
  intro G h
  have d := o G (Finset.erase_subset H I h)
  have p := ratio (x:=(central H).val) s d (L:=1) le_rfl
    (by rw [dist_comm,one_mul])
  rw [mul_one] at p
  exact (pow_le_pow_left₀ (by positivity) p _).trans
    (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))

@[expose] public def count (c : ℂ) (C : ℝ) (n : ℕ) (H : ↑components) :=
  mass n (group c C n H)

public theorem Nearest.power (h : Nearest c n H) (a : 1 ≤ C) (s : c ∉ attracting)
    (v : Low c C n) :
    (dist c (central H).val * jac H)^(n/period H) ≤ C * (2*Real.exp 1 ^ 2)^count c C n H := by
  have u := h.fit a s
  apply (u.comparison a s v).trans
  rw [count,mul_pow 2,← mul_assoc,mul_comm C]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (influence_le u.outer s n) (zero_le_one.trans a)) (by positivity)

public lemma growth_one : 1 ≤ 2*Real.exp 1 ^ 2 :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (Real.one_le_exp (by norm_num)))

public theorem Nearest.bound (h : Nearest c n H) (a : 1 ≤ C) (s : c ∉ attracting)
    (v : Low c C n) (b : count c C n H ≤ m*(n/period H)) :
    dist c (central H).val * jac H ≤ C * (2*Real.exp 1 ^ 2)^m := by
  have p := Nat.div_pos h.1 (period_pos H)
  have l := one_pos.trans_le a
  have w := pow_le_pow_right₀ a (show 1 ≤ n/period H from p)
  rw [pow_one] at w
  apply le_of_pow_le_pow_left₀ p.ne' (by positivity)
  apply (h.power a s v).trans
  rw [mul_pow C,← pow_mul]
  exact mul_le_mul w (pow_le_pow_right₀ growth_one b) (by positivity) (by positivity)

end Cluster

end
end MandelbrotArea.Periods.Renorm.Visits
